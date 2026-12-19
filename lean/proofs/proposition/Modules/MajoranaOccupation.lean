import Mathlib

open scoped BigOperators ComplexOrder Matrix Kronecker
open Matrix Unitary

namespace FermionicRenyiAboveOne

def skewJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

def majoranaComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

noncomputable def binaryRenyi (α t : ℝ) : ℝ :=
  Real.log (Real.rpow ((1 + t) / 2) α + Real.rpow ((1 - t) / 2) α) / (1 - α)

theorem binaryRenyi_neg (α t : ℝ) : binaryRenyi α (-t) = binaryRenyi α t := by
  unfold binaryRenyi
  rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, add_comm]

noncomputable def spectralSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (H : Matrix ι ι ℂ) (hH : H.IsHermitian) : ℝ :=
  ∑ i, f (hH.eigenvalues i)

private theorem spectralSum_eq_of_diagonal_charpoly {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : κ → ℝ)
    (hchar : H.charpoly = (diagonal fun i => (d i : ℂ)).charpoly) (f : ℝ → ℝ) :
    spectralSum f H hH = ∑ i, f (d i) := by
  have har : (diagonal fun i => (d i : ℂ)).charpoly.roots =
      Multiset.map (fun i => (d i : ℂ)) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := by rfl
  have hs := congrArg (fun p : Polynomial ℂ => (p.roots.map fun z : ℂ => f z.re).sum) hchar
  simpa only [hH.roots_charpoly_eq_eigenvalues, har, Multiset.map_map, Function.comp_apply,
    hcast, Complex.ofReal_re, Finset.sum, spectralSum] using hs

theorem hermitian_of_real_symmetric {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.transpose = M) : (M.map Complex.ofReal).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  simp [hij]

private theorem majoranaComplex_isHermitian : majoranaComplex.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [majoranaComplex]

private def pairColumns : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; Complex.I, -Complex.I]

private noncomputable def pairInverse : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1/2, -Complex.I/2; 1/2, Complex.I/2]

private def pairSigns : Fin 2 → ℝ := ![1,-1]

private theorem pairInverse_mul : pairInverse * pairColumns = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairColumns, pairInverse, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      div_mul_eq_mul_div, Complex.I_mul_I]

private theorem pair_action :
    majoranaComplex = pairColumns * diagonal (fun i => (pairSigns i : ℂ)) * pairInverse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairColumns, pairInverse, majoranaComplex, pairSigns, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMul_diagonal, mul_div_assoc, Complex.I_mul_I] <;> ring

private theorem charpoly_of_left_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D V : Matrix ι ι ℂ) (hUV : V * U = 1) : (U * D * V).charpoly = D.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUV, Matrix.one_mul]

noncomputable def majoranaCovariance {ι : Type*} (M : Matrix ι ι ℝ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  M ⊗ₖ skewJ

theorem majoranaCovariance_transpose {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.transpose = M) : (majoranaCovariance M).transpose = -majoranaCovariance M := by
  ext ⟨i,p⟩ ⟨j,q⟩
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  fin_cases p <;> fin_cases q <;> norm_num [majoranaCovariance, Matrix.kronecker_apply, skewJ, hij]

theorem majoranaCovariance_i {ι : Type*} (M : Matrix ι ι ℝ) :
    Complex.I • (majoranaCovariance M).map Complex.ofReal =
      M.map Complex.ofReal ⊗ₖ majoranaComplex := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases p <;> fin_cases q <;>
    norm_num [majoranaCovariance, Matrix.kronecker_apply, skewJ, majoranaComplex, mul_comm]

private theorem spectrum_majorana {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M ⊗ₖ majoranaComplex).charpoly =
      (diagonal fun j : ι × Fin 2 => ((hM.eigenvalues j.1 * pairSigns j.2 : ℝ) : ℂ)).charpoly := by
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hM.eigenvalues)
  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
  let V : Matrix ι ι ℂ := ↑(star hM.eigenvectorUnitary)
  have hU : M = U * D * V := by simpa only [conjStarAlgAut_apply, U, D, V, Unitary.coe_star] using hM.spectral_theorem
  have hV : V * U = 1 := Unitary.coe_star_mul_self _
  calc
    (M ⊗ₖ majoranaComplex).charpoly =
      ((U ⊗ₖ pairColumns) * (D ⊗ₖ diagonal (fun i => (pairSigns i : ℂ))) *
        (V ⊗ₖ pairInverse)).charpoly := by
          rw [hU, pair_action, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    _ = (D ⊗ₖ diagonal (fun i => (pairSigns i : ℂ))).charpoly := by
      apply charpoly_of_left_inv
      rw [← Matrix.mul_kronecker_mul, hV, pairInverse_mul, Matrix.one_kronecker_one]
    _ = _ := by
      simp [D, Matrix.diagonal_kronecker_diagonal]

theorem majoranaLift_isHermitian {ι : Type*} {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : (M ⊗ₖ majoranaComplex).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.eq, majoranaComplex_isHermitian.eq]

noncomputable def majoranaEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (H : Matrix ι ι ℂ) : ℝ := by
  classical
  exact if h : H.IsHermitian then (1/2 : ℝ) * spectralSum (binaryRenyi α) H h else 0

theorem entropy_majoranaLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    majoranaEntropy α (M ⊗ₖ majoranaComplex) = spectralSum (binaryRenyi α) M hM := by
  classical
  rw [majoranaEntropy, dite_eq_left (majoranaLift_isHermitian hM),
    spectralSum_eq_of_diagonal_charpoly _ _ (spectrum_majorana hM)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, pairSigns, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    mul_neg, binaryRenyi_neg, spectralSum]
  rw [Finset.sum_add_distrib]
  ring


private theorem eigenvalue_of_diagonal_charpoly {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (d : κ → ℝ)
    (hchar : H.charpoly = (diagonal fun i => (d i : ℂ)).charpoly) (i : ι) :
    ∃ j, hH.eigenvalues i = d j := by
  have har : (diagonal fun i => (d i : ℂ)).charpoly.roots =
      Multiset.map (fun i => (d i : ℂ)) Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hm : (RCLike.ofReal (hH.eigenvalues i) : ℂ) ∈ H.charpoly.roots := by
    rw [hH.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [hchar, har] at hm
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j, (congrArg Complex.re hj).symm⟩

private theorem one_sub_psd_of_eigenvalues_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : ∀ i, hH.eigenvalues i ≤ 1) :
    (1 - H).PosSemidef := by
  let U := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  let aut := conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hH' : H = aut D := hH.spectral_theorem
  have hD : (1 - D).PosSemidef := by
    rw [show 1 - D = diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) by
      ext i j
      by_cases hij : i = j <;> simp [D, hij], Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (h i)
  rw [hH', ← map_one aut, ← map_sub aut]
  change (aut (1 - D)).PosSemidef
  simpa only [aut, conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose]
    using hD.mul_mul_conjTranspose_same (↑U : Matrix ι ι ℂ)

theorem majoranaCovariance_physical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.transpose = M)
    (hBounds : ∀ i, -1 ≤ (hermitian_of_real_symmetric hM).eigenvalues i ∧
      (hermitian_of_real_symmetric hM).eigenvalues i ≤ 1) :
    (1 - Complex.I • (majoranaCovariance M).map Complex.ofReal).PosSemidef := by
  rw [majoranaCovariance_i]
  have hm := hermitian_of_real_symmetric hM
  have hh := majoranaLift_isHermitian hm
  apply one_sub_psd_of_eigenvalues_le hh
  intro i
  obtain ⟨⟨j,p⟩, hp⟩ := eigenvalue_of_diagonal_charpoly hh _ (spectrum_majorana hm) i
  rw [hp]
  have hj := hBounds j
  fin_cases p <;> simp [pairSigns] <;> linarith

noncomputable def centeredOccupation {ι : Type*} [DecidableEq ι]
    (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • X - 1

theorem centeredOccupation_transpose {ι : Type*} [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.transpose = X) :
    (centeredOccupation X).transpose = centeredOccupation X := by
  simp [centeredOccupation, Matrix.transpose_smul, Matrix.transpose_sub, hX]

private theorem centeredOccupation_map {ι : Type*} [DecidableEq ι] (X : Matrix ι ι ℝ) :
    (centeredOccupation X).map Complex.ofReal = (2 : ℂ) • X.map Complex.ofReal - 1 := by
  ext i j
  by_cases hij : i = j <;>
    simp [centeredOccupation, hij, Complex.ofReal_mul, Complex.ofReal_sub]

-- The same diagonalizer works after the affine change of occupation coordinates.
private theorem charpoly_centeredOccupation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : (X.map Complex.ofReal).IsHermitian) :
    ((centeredOccupation X).map Complex.ofReal).charpoly =
      (diagonal fun j => ((2 * hX.eigenvalues j - 1 : ℝ) : ℂ)).charpoly := by
  let U := hX.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hX.eigenvalues)
  let aut := conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hXD : X.map Complex.ofReal = aut D := hX.spectral_theorem
  have hshift : (centeredOccupation X).map Complex.ofReal = aut ((2 : ℂ) • D - 1) := by
    rw [centeredOccupation_map, hXD, map_sub, map_smul, map_one]
  rw [hshift]
  have hdiag : (2 : ℂ) • D - 1 =
      diagonal (fun j => ((2 * hX.eigenvalues j - 1 : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  rw [hdiag]
  apply charpoly_of_left_inv
  exact Unitary.coe_star_mul_self U

noncomputable def occupationRenyi (α x : ℝ) : ℝ :=
  Real.log (Real.rpow x α + Real.rpow (1 - x) α) / (1 - α)

private theorem binaryRenyi_centered (α x : ℝ) :
    binaryRenyi α (2 * x - 1) = occupationRenyi α x := by
  unfold binaryRenyi occupationRenyi
  rw [show (1 + (2 * x - 1)) / 2 = x by ring, show (1 - (2 * x - 1)) / 2 = 1 - x by ring]

theorem entropy_centeredOccupation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) {X : Matrix ι ι ℝ} (hX : X.transpose = X) :
    majoranaEntropy α (Complex.I • (majoranaCovariance (centeredOccupation X)).map Complex.ofReal)
      = spectralSum (occupationRenyi α) (X.map Complex.ofReal) (hermitian_of_real_symmetric hX) := by
  rw [majoranaCovariance_i, entropy_majoranaLift _ (hermitian_of_real_symmetric
    (centeredOccupation_transpose hX))]
  rw [spectralSum_eq_of_diagonal_charpoly _ _ (charpoly_centeredOccupation (hermitian_of_real_symmetric hX))]
  simp only [binaryRenyi_centered, spectralSum]

theorem majoranaCovariance_centered_physical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.transpose = X)
    (hBounds : ∀ i, 0 ≤ (hermitian_of_real_symmetric hX).eigenvalues i ∧
      (hermitian_of_real_symmetric hX).eigenvalues i ≤ 1) :
    (1 - Complex.I • (majoranaCovariance (centeredOccupation X)).map Complex.ofReal).PosSemidef := by
  apply majoranaCovariance_physical (centeredOccupation_transpose hX)
  intro i
  obtain ⟨j, hj⟩ := eigenvalue_of_diagonal_charpoly
    (hermitian_of_real_symmetric (centeredOccupation_transpose hX)) _
    (charpoly_centeredOccupation (hermitian_of_real_symmetric hX)) i
  rw [hj]
  have hb := hBounds j
  constructor <;> linarith

end FermionicRenyiAboveOne
