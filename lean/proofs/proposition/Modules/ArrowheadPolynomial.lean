import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Matrix Polynomial
open scoped BigOperators

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An arrowhead matrix with an arbitrary row and column at the central site. -/
def arrowhead (s : ℝ) (b row col : ι → ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => s) (Matrix.of fun _ j => row j)
    (Matrix.of fun i _ => col i) (Matrix.diagonal b)

omit [Fintype ι] in
theorem arrowhead_transpose (s : ℝ) (b row col : ι → ℝ) :
    (arrowhead s b row col).transpose = arrowhead s b col row := by
  unfold arrowhead
  rw [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose]
  rfl

private theorem arrowhead_det_of_nonzero (s : ℝ) (b row col : ι → ℝ) (hb : ∀ i, b i ≠ 0) :
    (arrowhead s b row col).det =
      s * (∏ i, b i) - ∑ i, row i * col i * ∏ j ∈ Finset.univ.erase i, b j := by
  let : Invertible (Matrix.diagonal b) :=
    ⟨Matrix.diagonal (fun i => (b i)⁻¹), by
      rw [Matrix.diagonal_mul_diagonal]
      simp [hb],
    by
      rw [Matrix.diagonal_mul_diagonal]
      simp [hb]⟩
  unfold arrowhead
  rw [Matrix.det_fromBlocks₂₂, Matrix.det_diagonal, Matrix.det_unique]
  change (∏ i, b i) * (s -
    ((Matrix.of (fun (_ : Unit) j => row j)) *
      Matrix.diagonal (fun i => (b i)⁻¹) * Matrix.of (fun (i : ι) (_ : Unit) => col i))
      () ()) = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.of_apply]
  rw [mul_sub, mul_comm (∏ i, b i) s, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
  field_simp [hb i]

private theorem scalar_sub_arrowhead (z s : ℝ) (b row col : ι → ℝ) :
    Matrix.scalar _ z - arrowhead s b row col =
      arrowhead (z - s) (fun i => z - b i) (fun i => -row i) (fun i => -col i) := by
  ext (i | i) (j | j)
  · cases i
    cases j
    simp [arrowhead, Matrix.scalar_apply, Matrix.fromBlocks_apply₁₁]
  · simp [arrowhead, Matrix.scalar_apply, Matrix.fromBlocks_apply₁₂]
  · simp [arrowhead, Matrix.scalar_apply, Matrix.fromBlocks_apply₂₁]
  · by_cases h : i = j <;>
      simp [arrowhead, Matrix.scalar_apply, Matrix.fromBlocks_apply₂₂, h]

/-- Exact characteristic polynomial of a finite arrowhead matrix. -/
theorem arrowhead_charpoly (s : ℝ) (b row col : ι → ℝ) :
    (arrowhead s b row col).charpoly =
      (X - C s) * (∏ i, (X - C (b i))) -
        ∑ i, C (row i * col i) * ∏ j ∈ Finset.univ.erase i, (X - C (b j)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hInf : (Set.range b)ᶜ.Infinite := (Set.finite_range b).infinite_compl
  apply hInf.mono
  intro z hz
  have hb : ∀ i, z - b i ≠ 0 := fun i =>
    sub_ne_zero.mpr (fun he => hz ⟨i, he.symm⟩)
  change (arrowhead s b row col).charpoly.eval z = _
  rw [Matrix.eval_charpoly, scalar_sub_arrowhead, arrowhead_det_of_nonzero _ _ _ _ hb]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_finsetSum, neg_mul_neg]

/-- Evaluation at a real number remains exact at the peripheral diagonal values. -/
theorem arrowhead_eval_charpoly (s z : ℝ) (b row col : ι → ℝ) :
    (arrowhead s b row col).charpoly.eval z =
      (z - s) * (∏ i, (z - b i)) -
        ∑ i, row i * col i * ∏ j ∈ Finset.univ.erase i, (z - b j) := by
  rw [arrowhead_charpoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_finsetSum]

omit [Fintype ι] in
private theorem prod_mul_sum_div (S : Finset ι) (d w : ι → ℝ)
    (hd : ∀ j ∈ S, d j ≠ 0) :
    (∏ j ∈ S, d j) * (∑ j ∈ S, w j / d j) =
      ∑ j ∈ S, w j * ∏ k ∈ S.erase j, d k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_prod_erase S d hj]
  field_simp [hd j hj]

/-- The secular equation near the central diagonal value, away from the peripheral values. -/
theorem arrowhead_root_center (s z : ℝ) (b row col : ι → ℝ)
    (hb : ∀ j, z ≠ b j) :
    (arrowhead s b row col).charpoly.eval z = 0 ↔
      z - s = ∑ j, row j * col j / (z - b j) := by
  have hprod : (∏ j, (z - b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hb j))
  rw [arrowhead_eval_charpoly, ← prod_mul_sum_div _ _ _
    (fun j _ => sub_ne_zero.mpr (hb j))]
  rw [mul_comm (z - s), ← mul_sub, mul_eq_zero, or_iff_right hprod, sub_eq_zero]

/-- The secular equation near a peripheral diagonal value. The root may equal that value. -/
theorem arrowhead_root_peripheral (s z : ℝ) (b row col : ι → ℝ) (i : ι)
    (hb : ∀ j, j ≠ i → z ≠ b j) :
    (arrowhead s b row col).charpoly.eval z = 0 ↔
      (z - b i) * (z - s - ∑ j ∈ Finset.univ.erase i, row j * col j / (z - b j)) =
        row i * col i := by
  let d j := z - b j
  let w j := row j * col j
  let T := Finset.univ.erase i
  have hd : ∀ j ∈ T, d j ≠ 0 :=
    fun j hj => sub_ne_zero.mpr (hb j (Finset.ne_of_mem_erase hj))
  have hprod : (∏ j ∈ T, d j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have hsplit :
      (∑ j, w j * ∏ k ∈ Finset.univ.erase j, d k) =
        w i * (∏ k ∈ T, d k) + d i * (∑ j ∈ T, w j * ∏ k ∈ T.erase j, d k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase _ d hij, Finset.erase_right_comm]
    ring
  rw [arrowhead_eval_charpoly]
  change (z - s) * (∏ j, d j) - (∑ j, w j * ∏ k ∈ Finset.univ.erase j, d k) = 0 ↔
    d i * (z - s - ∑ j ∈ T, w j / d j) = w i
  rw [hsplit, ← prod_mul_sum_div T d w hd, ← Finset.mul_prod_erase Finset.univ d
    (Finset.mem_univ i)]
  have hf :
      (z - s) * (d i * ∏ j ∈ T, d j) -
        (w i * (∏ j ∈ T, d j) + d i * ((∏ j ∈ T, d j) * ∑ j ∈ T, w j / d j)) =
      (∏ j ∈ T, d j) * (d i * (z - s - ∑ j ∈ T, w j / d j) - w i) := by ring
  rw [hf, mul_eq_zero, or_iff_right hprod, sub_eq_zero]

/-- A real arrowhead eigenvalue is exactly a zero of its characteristic polynomial. -/
theorem arrowhead_mem_spectrum_iff (s z : ℝ) (b row col : ι → ℝ) :
    z ∈ spectrum ℝ (arrowhead s b row col) ↔ (arrowhead s b row col).charpoly.eval z = 0 :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

end FermionicRenyiAboveOne
