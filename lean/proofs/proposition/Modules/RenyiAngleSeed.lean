import RenyiCenteredExtension
import RenyiAxisKernel

open Set Complex Filter
open scoped Topology

namespace FermionicRenyiAboveOne

noncomputable def imaginaryGermKernel (G : ℂ → ℂ) (x y : ℝ) : ℝ :=
  ((G ((x : ℂ)*I)).im + (G ((y : ℂ)*I)).im) / (x+y)

theorem axisHeight_zero : axisHeight 0 = 0 := by
  simp [axisHeight]

theorem axisHeight_tendsto : Tendsto axisHeight (𝓝 0) (𝓝 0) := by
  have h := (axisHeight_analytic 0 (by simpa using Real.pi_pos)).continuousAt.tendsto
  rwa [axisHeight_zero] at h

theorem axisPoint_eq_center_height (θ : ℝ) (ht : |θ| < Real.pi/2) :
    axisPoint θ = ((1/2 : ℝ) : ℂ) + (axisHeight θ : ℂ)*I := by
  apply Complex.ext
  · rw [axisPoint_re θ ht, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero, Complex.ofReal_re]
  · simp only [axisPoint, polar_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add, axisHeight]

/-- The analytically extended centered germ agrees with the explicit
    imaginary-axis quotient close to the center and before the pole. -/
theorem eventual_axisValue_of_germ (α : ℝ) (hα : 1 < α) {G : ℂ → ℂ}
    (hG : ∀ᶠ z in 𝓝 (0 : ℂ), centeredNumerator α z = z^2*G z) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), θ ∈ axisInterval α →
      (G ((axisHeight θ : ℂ)*I)).im = axisValue α θ := by
  have ht0 : Tendsto (fun u : ℝ => (u : ℂ)*I) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun u : ℝ => (u : ℂ)*I) 0 := by fun_prop
    simpa only [ofReal_zero, zero_mul] using h.tendsto
  have hInc := (ht0.comp axisHeight_tendsto).eventually (centeredFactor_eq_difference hG)
  filter_upwards [hInc] with θ hy hθ
  have ht : |θ| < Real.pi/2 := by
    rw [abs_of_pos hθ.1]
    exact hθ.2.trans (axisInterval_bound α hα)
  have hne : (axisHeight θ : ℂ)*I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (axisHeight_pos α hα hθ).ne') I_ne_zero
  have he := hy hne
  change G ((axisHeight θ : ℂ)*I) =
    centeredDifference α (((1/2 : ℝ) : ℂ) + (axisHeight θ : ℂ)*I) at he
  rw [← axisPoint_eq_center_height θ ht] at he
  rw [he, centeredDifference_axisValue α θ ht hθ.1
    (cos_alpha_angle_pos α θ hα hθ.1 hθ.2).ne']

/-- A positive imaginary seed for the analytic germ would contradict the
    explicitly negative diagonal below the first pole. -/
theorem no_positive_imaginary_germ (α : ℝ) (hα : 1 < α) {G : ℂ → ℂ}
    (hG : ∀ᶠ z in 𝓝 (0 : ℂ), centeredNumerator α z = z^2*G z) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ FerRenyiKernel.PositiveOn (imaginaryGermKernel G) (Ioo 0 ε) := by
  rintro ⟨ε,hε,hpos⟩
  have hsmall : ∀ᶠ θ in 𝓝 (0 : ℝ), axisHeight θ < ε :=
    axisHeight_tendsto.eventually (gt_mem_nhds hε)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ((eventual_axisValue_of_germ α hα hG).and hsmall)
  let g := Real.pi/(2*α)
  have hg : 0 < g := div_pos Real.pi_pos (by linarith)
  let d := min δ g
  have hd : 0 < d := lt_min hδ hg
  have hsub : Ioo 0 d ⊆ axisInterval α := fun θ hθ => ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
  apply axisKernel_no_positive_open_seed α hα
  refine ⟨Ioo 0 d, isOpen_Ioo, nonempty_Ioo.mpr hd, hsub, ?_⟩
  intro n u hu
  have closeOn (θ : ℝ) (hθ : θ ∈ Ioo 0 d) : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
    exact hθ.2.trans_le (min_le_left _ _)
  have hRange (i : Fin n) : axisHeight (u i) ∈ Ioo 0 ε :=
    ⟨axisHeight_pos α hα (hsub (hu i)), (hh (closeOn _ (hu i))).2⟩
  have hMat := hpos n (axisHeight ∘ u) hRange
  convert hMat using 1
  ext i j
  have hi := (hh (closeOn _ (hu i))).1 (hsub (hu i))
  have hj := (hh (closeOn _ (hu j))).1 (hsub (hu j))
  simp only [Matrix.of_apply, axisKernel, imaginaryGermKernel, Function.comp_apply, hi, hj]

end FermionicRenyiAboveOne
