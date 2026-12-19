import MajoranaOccupation
import ViolatesAt

open scoped BigOperators ComplexOrder Matrix Kronecker
open Matrix

namespace FermionicRenyiAboveOne

abbrev MajoranaSites {ι : Type*} (S : Finset ι) := { a : ι × Fin 2 // a.1 ∈ S }

private def restrictedPairEquiv {ι : Type*} (S : Finset ι) :
    (S × Fin 2) ≃ MajoranaSites S where
  toFun x := ⟨(x.1, x.2), x.1.property⟩
  invFun x := (⟨x.val.1, x.property⟩, x.val.2)
  left_inv := by rintro ⟨⟨i, hi⟩, j⟩; rfl
  right_inv := by rintro ⟨⟨i, j⟩, hi⟩; rfl

def occupationRestriction {ι : Type*} (X : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ :=
  X.submatrix Subtype.val Subtype.val

theorem occupationRestriction_transpose {ι : Type*} {X : Matrix ι ι ℝ}
    (hX : X.transpose = X) (S : Finset ι) :
    (occupationRestriction X S).transpose = occupationRestriction X S := by
  ext i j
  exact congrFun (congrFun hX i.val) j.val

private theorem centeredOccupation_restrict {ι : Type*} [DecidableEq ι]
    (X : Matrix ι ι ℝ) (S : Finset ι) :
    occupationRestriction (centeredOccupation X) S =
      centeredOccupation (occupationRestriction X S) := by
  have hOne : (1 : Matrix ι ι ℝ).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) = 1 :=
    Matrix.submatrix_one _ Subtype.val_injective
  change (2 : ℝ) • occupationRestriction X S -
    (1 : Matrix ι ι ℝ).submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) = _
  rw [hOne]
  rfl

private theorem majoranaEntropy_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (α : ℝ) (e : ι ≃ κ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    majoranaEntropy α (H.reindex e e) = majoranaEntropy α H := by
  classical
  have hR : (H.reindex e e).IsHermitian := hH.submatrix e.symm
  rw [majoranaEntropy, majoranaEntropy, dite_eq_left hR, dite_eq_left hH]
  have h := congrArg (fun p : Polynomial ℂ => (p.roots.map fun z : ℂ => binaryRenyi α z.re).sum)
    (Matrix.charpoly_reindex e H)
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  have hs : spectralSum (binaryRenyi α) (H.reindex e e) hR =
      spectralSum (binaryRenyi α) H hH := by
    simpa only [hR.roots_charpoly_eq_eigenvalues, hH.roots_charpoly_eq_eigenvalues,
      Multiset.map_map, Function.comp_apply, hcast, Finset.sum, spectralSum] using h
  rw [hs]

noncomputable def occupationEntropy {ι : Type*} [DecidableEq ι]
    (α : ℝ) {X : Matrix ι ι ℝ} (hX : X.transpose = X) (S : Finset ι) : ℝ :=
  spectralSum (occupationRenyi α) ((occupationRestriction X S).map Complex.ofReal)
    (hermitian_of_real_symmetric (occupationRestriction_transpose hX S))

theorem entropy_centeredOccupation_restriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) {X : Matrix ι ι ℝ} (hX : X.transpose = X) (S : Finset ι) :
    majoranaEntropy α
      ((Complex.I • (majoranaCovariance (centeredOccupation X)).map Complex.ofReal).submatrix
        (fun p : MajoranaSites S => p.val) (fun p : MajoranaSites S => p.val)) =
      occupationEntropy α hX S := by
  classical
  let Y := occupationRestriction X S
  let e := restrictedPairEquiv S
  let H := Complex.I • (majoranaCovariance (centeredOccupation Y)).map Complex.ofReal
  have hH : H.IsHermitian := by
    dsimp [H]
    rw [majoranaCovariance_i]
    exact majoranaLift_isHermitian (hermitian_of_real_symmetric
      (centeredOccupation_transpose (occupationRestriction_transpose hX S)))
  have he : H.reindex e e =
      (Complex.I • (majoranaCovariance (centeredOccupation X)).map Complex.ofReal).submatrix
        (fun p : MajoranaSites S => p.val) (fun p : MajoranaSites S => p.val) := by
    ext ⟨⟨i,p⟩,hi⟩ ⟨⟨j,q⟩,hj⟩
    dsimp [H, e, restrictedPairEquiv, Y]
    rw [← centeredOccupation_restrict]
    rfl
  rw [← he, majoranaEntropy_reindex α e hH]
  exact entropy_centeredOccupation α (occupationRestriction_transpose hX S)

theorem violatesAt_of_occupation {n : ℕ} (α : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.transpose = X)
    (hBounds : ∀ i, 0 ≤ (hermitian_of_real_symmetric hX).eigenvalues i ∧
      (hermitian_of_real_symmetric hX).eigenvalues i ≤ 1)
    {A B C : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hABC : A ∪ B ∪ C = Finset.univ)
    (hgap : occupationEntropy α hX (A ∪ B) + occupationEntropy α hX (B ∪ C) -
      occupationEntropy α hX (A ∪ B ∪ C) - occupationEntropy α hX B < 0) : ViolatesAt α := by
  classical
  let Γ := majoranaCovariance (centeredOccupation X)
  let H := Complex.I • Γ.map Complex.ofReal
  refine ⟨n, Γ, A, B, C, majoranaCovariance_transpose (centeredOccupation_transpose hX),
    majoranaCovariance_centered_physical hX hBounds, hA,hB,hC,hAB,hAC,hBC,hABC,?_⟩
  let f (S : Finset (Fin n)) := majoranaEntropy α
    (H.submatrix (fun p : MajoranaSites S => p.val) (fun p : MajoranaSites S => p.val))
  change f (A ∪ B) + f (B ∪ C) - f (A ∪ B ∪ C) - f B < 0
  have hf (S : Finset (Fin n)) : f S = occupationEntropy α hX S :=
    entropy_centeredOccupation_restriction α hX S
  simpa only [hf] using hgap

end FermionicRenyiAboveOne
