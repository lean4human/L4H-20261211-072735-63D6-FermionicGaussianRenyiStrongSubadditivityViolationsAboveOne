import RenyiPolar
import Mathlib.Analysis.Analytic.Order

open Complex Filter
open scoped Topology

namespace FermionicRenyiAboveOne

theorem complexDerivative_center_analytic (α : ℝ) :
    AnalyticAt ℂ (complexDerivative α) ((1/2 : ℝ) : ℂ) := by
  have hp : 0 < (1/2 : ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  have hd : complexDen α ((1/2 : ℝ) : ℂ) ≠ 0 := by
    unfold complexDen
    have he : 1-((1/2 : ℝ) : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
    rw [he, ← Complex.ofReal_cpow (by norm_num : 0 ≤ (1/2 : ℝ))]
    exact_mod_cast (add_pos hp hp).ne'
  exact complexDerivative_analytic α _ (by norm_num) (by norm_num) hd

theorem complexDerivative_center_derivative (α : ℝ) (hα : 1 < α) :
    HasDerivAt (complexDerivative α) ((-4*α : ℝ) : ℂ) ((1/2 : ℝ) : ℂ) := by
  let s : ℝ := 1/2
  let f := complexDerivative α
  have hc : HasDerivAt f (deriv f (s : ℂ)) (s : ℂ) :=
    (complexDerivative_center_analytic α).differentiableAt.hasDerivAt
  have ht : HasDerivAt (fun x : ℝ => f (x : ℂ)) ((-4*α : ℝ) : ℂ) s := by
    refine (binaryRenyiDerivative_hasDerivAt_center α hα).ofReal_comp.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 0 < s by norm_num [s]) (show s < 1 by norm_num [s])]
      with x hx
    exact complexDerivative_ofReal α x hx.1.le hx.2.le
  have he := hc.comp_ofReal.unique ht
  rw [← he]
  exact hc

theorem complexDerivative_sub_one (α : ℝ) (z : ℂ) :
    complexDerivative α (1-z) = -complexDerivative α z := by
  unfold complexDerivative complexDen
  rw [sub_sub_cancel]
  have hd : (1-z)^(α : ℂ) + z^(α : ℂ) = z^(α : ℂ) + (1-z)^(α : ℂ) := add_comm _ _
  rw [hd]
  ring

noncomputable def centeredNumerator (α : ℝ) (z : ℂ) : ℂ :=
  -(complexDerivative α (((1/2 : ℝ) : ℂ)+z) + (4*(α : ℂ))*z)

theorem centeredNumerator_analytic (α : ℝ) : AnalyticAt ℂ (centeredNumerator α) 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ => ((1/2 : ℝ) : ℂ)+z) 0 := by fun_prop
  have h' : AnalyticAt ℂ (complexDerivative α) (((1/2 : ℝ) : ℂ)+(0 : ℂ)) := by
    simpa only [add_zero] using complexDerivative_center_analytic α
  exact ((h'.comp h).add (by fun_prop)).neg

theorem centeredNumerator_zero (α : ℝ) : centeredNumerator α 0 = 0 := by
  unfold centeredNumerator
  rw [add_zero, mul_zero, add_zero, complexDerivative_ofReal α _ (by norm_num) (by norm_num),
    binaryRenyiDerivative_center, Complex.ofReal_zero, neg_zero]

theorem centeredNumerator_deriv_zero (α : ℝ) (hα : 1 < α) :
    deriv (centeredNumerator α) 0 = 0 := by
  have h : HasDerivAt (fun z : ℂ => ((1/2 : ℝ) : ℂ)+z) 1 0 := by
    convert (hasDerivAt_const (0 : ℂ) ((1/2 : ℝ) : ℂ)).add
      (hasDerivAt_id (0 : ℂ)) using 1
    · rfl
    · exact (zero_add (1 : ℂ)).symm
  have d : HasDerivAt (complexDerivative α) ((-4*α : ℝ) : ℂ)
      (((1/2 : ℝ) : ℂ)+(0 : ℂ)) := by
    simpa only [add_zero] using complexDerivative_center_derivative α hα
  have hlin : HasDerivAt (fun z : ℂ => (4*(α : ℂ))*z) (4*(α : ℂ)) 0 := by
    convert (hasDerivAt_id (0 : ℂ)).const_mul (4*(α : ℂ)) using 1
    · rfl
    · exact (mul_one (4*(α : ℂ))).symm
  have hd := (((d.comp 0 h).add hlin).neg).deriv
  change deriv (centeredNumerator α) 0 = _ at hd
  push_cast at hd
  rw [hd]
  ring

/-- The centered divided difference extends analytically across its center. -/
theorem centeredNumerator_factor (α : ℝ) (hα : 1 < α) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), centeredNumerator α z = z^2 * G z := by
  have ha := centeredNumerator_analytic α
  have ho : (2 : ℕ) ≤ analyticOrderAt (centeredNumerator α) 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
    intro k hk
    interval_cases k
    · simpa only [iteratedDeriv_zero] using centeredNumerator_zero α
    · simpa only [iteratedDeriv_one] using centeredNumerator_deriv_zero α hα
  obtain ⟨G,hG,h⟩ := (natCast_le_analyticOrderAt ha).mp ho
  exact ⟨G,hG,by simpa only [sub_zero, smul_eq_mul] using h⟩


theorem centeredNumerator_odd (α : ℝ) (z : ℂ) :
    centeredNumerator α (-z) = -centeredNumerator α z := by
  unfold centeredNumerator
  have h : ((1/2 : ℝ) : ℂ) + -z = 1-(((1/2 : ℝ) : ℂ)+z) := by
    push_cast
    ring
  rw [h, complexDerivative_sub_one]
  ring

theorem centeredFactor_odd {α : ℝ} {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), centeredNumerator α z = z^2*G z) :
    G 0 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), G (-z) = -G z := by
  have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuousAt_neg (x := (0 : ℂ))).tendsto
  have hh := hn.eventually h
  have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), G (-z) = -G z := by
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
      hh.filter_mono nhdsWithin_le_nhds] with z hz hzF hnF
    have hz' : z ≠ 0 := hz
    rw [centeredNumerator_odd, hzF, neg_pow_two, ← mul_neg] at hnF
    exact ((mul_right_inj' (pow_ne_zero 2 hz')).mp hnF).symm
  have hl : Tendsto (fun z : ℂ => G (-z)) (𝓝[≠] 0) (𝓝 (G 0)) :=
    (hG.continuousAt.tendsto.comp hn).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun z : ℂ => -G z) (𝓝[≠] 0) (𝓝 (-G 0)) :=
    hG.continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : G 0 = 0 := by
    have hz := tendsto_nhds_unique_of_eventuallyEq hl hr hp
    linear_combination hz / 2
  refine ⟨hzero, ?_⟩
  filter_upwards [h,hh] with z hzF hnF
  by_cases hz : z = 0
  · simp [hz,hzero]
  · rw [centeredNumerator_odd, hzF, neg_pow_two, ← mul_neg] at hnF
    exact ((mul_right_inj' (pow_ne_zero 2 hz)).mp hnF).symm

noncomputable def centeredRealDifference (α x : ℝ) : ℝ :=
  -(binaryRenyiDerivative α (1/2+x) + 4*α*x) / x^2

theorem centeredFactor_real {α : ℝ} {G : ℂ → ℂ} (h0 : G 0 = 0)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), centeredNumerator α z = z^2*G z) :
    ∀ᶠ x : ℝ in 𝓝 0, G (x : ℂ) = (centeredRealDifference α x : ℂ) := by
  have ht : Tendsto (ofReal : ℝ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa only [ofReal_zero] using continuous_ofReal.continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually h, Ioo_mem_nhds
    (show (-1/2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1/2 by norm_num)] with x hx hI
  by_cases hz : x = 0
  · subst x
    simp [h0, centeredRealDifference]
  · unfold centeredRealDifference
    push_cast
    have ha : complexDerivative α (((1/2 : ℝ) : ℂ)+(x : ℂ)) =
        (binaryRenyiDerivative α (1/2+x) : ℂ) := by
      rw [← Complex.ofReal_add]
      exact complexDerivative_ofReal _ _ (by linarith [hI.1]) (by linarith [hI.2])
    have hn := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz)
    unfold centeredNumerator at hx
    rw [ha] at hx
    apply (eq_div_iff hn).mpr
    simpa only [Complex.ofReal_div, Complex.ofReal_one, mul_comm (G (x : ℂ))] using hx.symm

/-- Off the center, the analytic germ agrees with the original quotient. -/
theorem centeredFactor_eq_difference {α : ℝ} {G : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), centeredNumerator α z = z^2*G z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      G z = centeredDifference α (((1/2 : ℝ) : ℂ)+z) := by
  filter_upwards [h] with z hzF hz
  unfold centeredDifference
  have hsub : (((1/2 : ℝ) : ℂ)+z)-(1/2 : ℂ)=z := by push_cast; ring
  rw [hsub]
  apply (eq_div_iff (pow_ne_zero 2 hz)).mpr
  simpa only [centeredNumerator, mul_comm (G z)] using hzF.symm

end FermionicRenyiAboveOne
