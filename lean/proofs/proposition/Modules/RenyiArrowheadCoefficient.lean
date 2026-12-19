import ArrowheadTraceCoefficient
import RenyiCenteredExtension
import Mathlib.Analysis.Calculus.Deriv.Shift

open scoped BigOperators

namespace FermionicRenyiAboveOne

private theorem centeredTaylorRemainder_binaryRenyi (α : ℝ) (hα : 1 < α) :
    centeredTaylorRemainder (binaryRenyiDerivative α) (1/2) =
      fun x => (-centeredRealDifference α) (x - 1/2) := by
  funext x
  unfold centeredTaylorRemainder centeredRealDifference
  rw [binaryRenyiDerivative_center, (binaryRenyiDerivative_hasDerivAt_center α hα).deriv]
  simp only [Pi.neg_apply, neg_div, neg_neg, sub_zero,
    show (1/2 : ℝ) + (x - 1/2) = x by ring]
  congr 1
  ring

theorem dslope_binaryRenyi_centeredTaylorRemainder (α : ℝ) (hα : 1 < α) (x y : ℝ) :
    dslope (centeredTaylorRemainder (binaryRenyiDerivative α) (1/2))
      (1/2 + x) (1/2 + y) = -dslope (centeredRealDifference α) x y := by
  rw [centeredTaylorRemainder_binaryRenyi α hα]
  have hx : (1 / 2 : ℝ) + x - 1 / 2 = x := by ring
  have hy : (1 / 2 : ℝ) + y - 1 / 2 = y := by ring
  by_cases hxy : y = x
  · subst y
    rw [dslope_same, dslope_same, deriv_comp_sub_const, hx, deriv.neg]
  · have hne : (1 / 2 : ℝ) + y ≠ 1 / 2 + x := fun h => hxy (add_left_cancel h)
    rw [dslope_of_ne _ hne, dslope_of_ne _ hxy, slope_def_field, slope_def_field]
    simp only [hx, hy, Pi.neg_apply, neg_sub_neg,
      show (1 / 2 : ℝ) + y - (1 / 2 + x) = y - x by ring]
    rw [← neg_div, neg_sub]

theorem binaryRenyiDerivative_differentiableAt (α x : ℝ) (hx : 0 < x) (h₁x : x < 1) :
    DifferentiableAt ℝ (binaryRenyiDerivative α) x := by
  have hr (r : ℝ) : DifferentiableAt ℝ (fun y : ℝ => y ^ r) x :=
    Real.differentiableAt_rpow_const_of_ne r hx.ne'
  have hc (c : ℝ) : DifferentiableAt ℝ (fun _ : ℝ => c) x := differentiableAt_const c
  have hs : DifferentiableAt ℝ (fun y : ℝ => 1 - y) x :=
    (hc 1).sub differentiableAt_id
  have hsr (r : ℝ) : DifferentiableAt ℝ (fun y : ℝ => (1 - y) ^ r) x :=
    (Real.differentiableAt_rpow_const_of_ne r (sub_pos.mpr h₁x).ne').comp x hs
  exact (((hc (α/(1-α))).mul ((hr (α-1)).sub (hsr (α-1)))).div
    ((hr α).add (hsr α)) (add_pos (Real.rpow_pos_of_pos hx _)
      (Real.rpow_pos_of_pos (sub_pos.mpr h₁x) _)).ne')

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed trace coefficient is exactly the quadratic form of the
negatively centered Rényi divided-difference kernel. -/
theorem arrowheadTraceSecond_renyi
    (α : ℝ) (hα : 1 < α) (y w : ι → ℝ) (hy : Function.Injective y)
    (hyn : ∀ i, y i ≠ 0) (hylo : ∀ i, -1/2 < y i) (hyhi : ∀ i, y i < 1/2) :
    let b := fun i => 1/2 + y i
    let g := binaryRenyiDerivative α
    2 * arrowheadTraceSecond (1/2) b g (fun i => |w i|) -
        arrowheadTraceSecond (1/2) b g (fun i => 2 * max (w i) 0) -
        arrowheadTraceSecond (1/2) b g (fun i => 2 * max (-w i) 0) =
      ∑ i, ∑ j, w i * w j * dslope (centeredRealDifference α) (y i) (y j) := by
  dsimp only
  have hb : Function.Injective (fun i => (1/2 : ℝ) + y i) :=
    fun _ _ h => hy (add_left_cancel h)
  have hbs : ∀ i, (1/2 : ℝ) + y i ≠ 1/2 := fun i h => hyn i (by linarith)
  have hg : ∀ i, DifferentiableAt ℝ (binaryRenyiDerivative α) (1/2 + y i) :=
    fun i => binaryRenyiDerivative_differentiableAt α _ (by linarith [hylo i])
      (by linarith [hyhi i])
  rw [arrowheadTraceSecond_signed _ _ _ _ hb hbs hg]
  simp only [dslope_binaryRenyi_centeredTaylorRemainder α hα, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

end FermionicRenyiAboveOne
