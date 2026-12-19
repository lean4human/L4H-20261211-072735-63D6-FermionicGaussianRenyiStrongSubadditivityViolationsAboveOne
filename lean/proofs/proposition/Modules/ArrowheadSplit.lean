import ArrowheadPolynomial
import Mathlib

open Matrix

namespace FermionicRenyiAboveOne

noncomputable def hadamardScale : ℝ := 1 / Real.sqrt 2

theorem hadamardScale_sq : hadamardScale^2 = 1/2 := by
  unfold hadamardScale
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

noncomputable def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  !![hadamardScale,hadamardScale;hadamardScale,-hadamardScale]

theorem hadamardTwo_transpose : hadamardTwoᵀ = hadamardTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem hadamardTwo_sq : hadamardTwo * hadamardTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp <;> nlinarith [hadamardScale_sq]

def endCoupling {ι : Type*} (u v : ι → ℝ) : Matrix (Fin 2) ι ℝ :=
  fun i j => if i = 0 then u j else v j

theorem hadamardTwo_coupling {ι : Type*} (u v : ι → ℝ) :
    hadamardTwo * endCoupling u v =
      endCoupling (fun j => hadamardScale * (u j + v j))
        (fun j => hadamardScale * (u j-v j)) := by
  ext i j
  fin_cases i <;> simp [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two, endCoupling] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real occupation matrix with two end levels and a diagonal environment. -/
noncomputable def twoEndStar (s : ℝ) (b u v : ι → ℝ) :
    Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ :=
  fromBlocks (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (endCoupling u v)
    (endCoupling u v)ᵀ (diagonal b)

noncomputable def endRotation : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ :=
  fromBlocks hadamardTwo 0 0 1

theorem endRotation_orthogonal :
    (endRotation (ι := ι)) * endRotationᵀ = 1 := by
  unfold endRotation
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [hadamardTwo_transpose, transpose_one, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hadamardTwo_sq, mul_one, Matrix.fromBlocks_one]

/-- Rotating the two end levels sends their couplings to symmetric and
    antisymmetric combinations while preserving the entire spectrum. -/
theorem rotate_twoEndStar (s : ℝ) (b u v : ι → ℝ) :
    endRotation * twoEndStar s b u v * endRotationᵀ =
      twoEndStar s b
        (fun j => hadamardScale * (u j+v j))
        (fun j => hadamardScale * (u j-v j)) := by
  unfold endRotation twoEndStar
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hadamardTwo_transpose, hadamardTwo_sq]
  have h : (hadamardTwo * endCoupling u v)ᵀ = (endCoupling u v)ᵀ * hadamardTwo := by
    rw [Matrix.transpose_mul, hadamardTwo_transpose]
  rw [← h, hadamardTwo_coupling]

end FermionicRenyiAboveOne
