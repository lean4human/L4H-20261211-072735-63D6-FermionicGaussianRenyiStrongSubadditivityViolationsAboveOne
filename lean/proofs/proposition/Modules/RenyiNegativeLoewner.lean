import RenyiAngleSeed
import OddKernelSeed

open Set Filter
open scoped Topology

namespace FermionicRenyiAboveOne

theorem dslope_eqOn_open {U : Set ℝ} {f g : ℝ → ℝ}
    (hU : IsOpen U) (h : EqOn f g U) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    dslope f x y = dslope g x y := by
  by_cases he : y = x
  · subst y
    rw [dslope_same, dslope_same]
    exact (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h).deriv_eq
  · rw [dslope_of_ne f he, dslope_of_ne g he]
    simp only [slope_def_field, h hx, h hy]

/-- The centered real Rényi derivative's divided-difference kernel fails
    positive semidefiniteness on every neighborhood of the center. -/
theorem centeredRealDifference_no_positive (α : ℝ) (hα : 1 < α)
    (S : Set ℝ) (hS : S ∈ 𝓝 (0 : ℝ)) :
    ¬ FerRenyiKernel.PositiveOn (dslope (centeredRealDifference α)) S := by
  intro hP
  obtain ⟨G,hG,he⟩ := centeredNumerator_factor α hα
  obtain ⟨h₀,hOdd⟩ := centeredFactor_odd hG he
  have hEq := centeredFactor_real h₀ he
  obtain ⟨δ,hδ,hEqLoc⟩ := Metric.eventually_nhds_iff.mp hEq
  let U : Set ℝ := Metric.ball 0 δ
  have ho : IsOpen U := Metric.isOpen_ball
  have hU : U ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hδ
  have hLoc : EqOn (fun x : ℝ => (G (x : ℂ)).re) (centeredRealDifference α) U := by
    intro x hx
    change (G (x : ℂ)).re = centeredRealDifference α x
    rw [hEqLoc (Metric.mem_ball.mp hx), Complex.ofReal_re]
  have localP : FerRenyiKernel.PositiveOn (dslope (fun x : ℝ => (G (x : ℂ)).re)) (S ∩ U) := by
    intro n v hv
    have oldP := hP n v (fun i => (hv i).1)
    convert oldP using 1
    ext i j
    exact dslope_eqOn_open ho hLoc (hv i).2 (hv j).2
  obtain ⟨ε,hε,hi⟩ := FerRenyiKernel.positive_imaginary_seed_of_odd_germ G hG hOdd
      (S ∩ U) (inter_mem hS hU) localP
  exact no_positive_imaginary_germ α hα he ⟨ε,hε,hi⟩

theorem centeredRealDifference_negative_matrix (α : ℝ) (hα : 1 < α)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (xs : Fin n → ℝ), (∀ i, |xs i| < δ) ∧
      ¬ (Matrix.of fun i j => dslope (centeredRealDifference α) (xs i) (xs j)).PosSemidef := by
  have h := centeredRealDifference_no_positive α hα (Metric.ball 0 δ)
    (Metric.ball_mem_nhds _ hδ)
  unfold FerRenyiKernel.PositiveOn at h
  push Not at h
  obtain ⟨n,xs,hxs,hn⟩ := h
  exact ⟨n,xs,fun i => by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hxs i,hn⟩

end FermionicRenyiAboveOne
