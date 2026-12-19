import ArrowheadSplit
import MajoranaOccupation

open Matrix

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real occupation spectral sum used in the four entropy terms. -/
noncomputable def symmetricSpectralSum (f : ℝ → ℝ) (X : Matrix ι ι ℝ)
    (hX : X.transpose = X) : ℝ :=
  spectralSum f (X.map Complex.ofReal) (hermitian_of_real_symmetric hX)

private theorem charpoly_complex_map (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map M Complex.ofRealHom

theorem symmetricSpectralSum_eq_add_of_charpoly {κ μ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (f : ℝ → ℝ) {X : Matrix ι ι ℝ} (hX : X.transpose = X)
    {A : Matrix κ κ ℝ} (hA : A.transpose = A)
    {B : Matrix μ μ ℝ} (hB : B.transpose = B)
    (hchar : X.charpoly = A.charpoly * B.charpoly) :
    symmetricSpectralSum f X hX =
      symmetricSpectralSum f A hA + symmetricSpectralSum f B hB := by
  classical
  have hc : (X.map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly * (B.map Complex.ofReal).charpoly := by
    rw [charpoly_complex_map, charpoly_complex_map, charpoly_complex_map, hchar, Polynomial.map_mul]
  have hs := congrArg (fun P : Polynomial ℂ => (P.roots.map fun z : ℂ => f z.re).sum) hc
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  simpa only [Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero), Multiset.map_add, Multiset.sum_add,
    (hermitian_of_real_symmetric hX).roots_charpoly_eq_eigenvalues,
    (hermitian_of_real_symmetric hA).roots_charpoly_eq_eigenvalues,
    (hermitian_of_real_symmetric hB).roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_apply, hcast, Finset.sum, spectralSum,
    symmetricSpectralSum] using hs

omit [Fintype ι] in
theorem twoEndStar_transpose (s : ℝ) (b u v : ι → ℝ) :
    (twoEndStar s b u v).transpose = twoEndStar s b u v := by
  unfold twoEndStar
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]

/-- Reorder the two end modes alongside the peripheral modes to which they couple. -/
def arrowheadSplitIndex (p : ι → Prop) [DecidablePred p] :
    ((Unit ⊕ {i // p i}) ⊕ (Unit ⊕ {i // ¬p i})) ≃ (Fin 2 ⊕ ι) where
  toFun
    | .inl (.inl _) => .inl 0
    | .inr (.inl _) => .inl 1
    | .inl (.inr i) => .inr i.val
    | .inr (.inr i) => .inr i.val
  invFun
    | .inl i => if i = 0 then .inl (.inl ()) else .inr (.inl ())
    | .inr i => if hp : p i then .inl (.inr ⟨i,hp⟩) else .inr (.inr ⟨i,hp⟩)
  left_inv := by
    rintro ((⟨⟩ | ⟨i, hi⟩) | (⟨⟩ | ⟨i, hi⟩))
    · rfl
    · dsimp only
      rw [dite_eq_left hi]
    · rfl
    · dsimp only
      rw [dite_eq_right hi]
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · by_cases hi : p i <;> simp [hi]

omit [Fintype ι] in
/-- The two sign groups become independent arrowhead matrices after the rotation. -/
theorem reindex_rotated_twoEndStar (s : ℝ) (b u v : ι → ℝ)
    (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i, p i → v i = u i) (hn : ∀ i, ¬p i → v i = -u i) :
    (twoEndStar s b
      (fun j => hadamardScale * (u j+v j))
      (fun j => hadamardScale * (u j-v j))).submatrix
      (arrowheadSplitIndex p) (arrowheadSplitIndex p) =
    fromBlocks
      (arrowhead s (fun i : {i // p i} => b i.val)
        (fun i => hadamardScale * (u i.val + u i.val))
        (fun i => hadamardScale * (u i.val + u i.val)))
      0 0
      (arrowhead s (fun i : {i // ¬p i} => b i.val)
        (fun i => hadamardScale * (u i.val + u i.val))
        (fun i => hadamardScale * (u i.val + u i.val))) := by
  classical
  have hne (x : {i // p i}) (y : {i // ¬p i}) : x.val ≠ y.val := by
    intro he
    exact y.property (he ▸ x.property)
  have hne' (x : {i // ¬p i}) (y : {i // p i}) : x.val ≠ y.val :=
    Ne.symm (hne y x)
  have hpos (i : {i // p i}) : v i.val = u i.val := hp i.val i.property
  have hneg (i : {i // ¬p i}) : v i.val = -u i.val := hn i.val i.property
  ext x y
  rcases x with (⟨⟩ | x) | (⟨⟩ | x) <;> rcases y with (⟨⟩ | y) | (⟨⟩ | y) <;>
    simp [arrowheadSplitIndex, twoEndStar, arrowhead, endCoupling, Matrix.diagonal_apply,
      hpos, hneg, hne, hne', Subtype.ext_iff, sub_eq_add_neg]

private theorem charpoly_twoEndStar_rotate (s : ℝ) (b u v : ι → ℝ) :
    (twoEndStar s b u v).charpoly =
      (twoEndStar s b (fun j => hadamardScale * (u j+v j))
        (fun j => hadamardScale * (u j-v j))).charpoly := by
  have hT : (endRotation (ι := ι)).transpose = endRotation := by
    simp [endRotation, Matrix.fromBlocks_transpose, hadamardTwo_transpose]
  rw [← rotate_twoEndStar, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hT]
  have hSq : (endRotation (ι := ι)) * endRotation = 1 := by
    simpa only [hT] using (endRotation_orthogonal (ι := ι))
  rw [hSq, Matrix.one_mul]

/-- The sign split adds spectral sums with every eigenvalue counted by its multiplicity. -/
theorem symmetricSpectralSum_twoEndStar (f : ℝ → ℝ) (s : ℝ) (b u v : ι → ℝ)
    (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i, p i → v i = u i) (hn : ∀ i, ¬p i → v i = -u i) :
    let uP (i : {i // p i}) := hadamardScale * (u i.val + u i.val)
    let uN (i : {i // ¬p i}) := hadamardScale * (u i.val + u i.val)
    let bP (i : {i // p i}) := b i.val
    let bN (i : {i // ¬p i}) := b i.val
    symmetricSpectralSum f (twoEndStar s b u v) (twoEndStar_transpose s b u v) =
      symmetricSpectralSum f (arrowhead s bP uP uP) (arrowhead_transpose s bP uP uP) +
      symmetricSpectralSum f (arrowhead s bN uN uN) (arrowhead_transpose s bN uN uN) := by
  dsimp only
  apply symmetricSpectralSum_eq_add_of_charpoly
  let e := arrowheadSplitIndex p
  let X := twoEndStar s b (fun j => hadamardScale * (u j+v j))
    (fun j => hadamardScale * (u j-v j))
  have he : X.charpoly = (X.submatrix e e).charpoly :=
    (Matrix.charpoly_reindex e.symm X).symm
  rw [charpoly_twoEndStar_rotate]
  change X.charpoly = _
  rw [he, reindex_rotated_twoEndStar s b u v p hp hn, Matrix.charpoly_fromBlocks_zero₂₁]

theorem symmetricSpectralSum_diagonal (f : ℝ → ℝ) (b : ι → ℝ) :
    symmetricSpectralSum f (diagonal b) (Matrix.diagonal_transpose b) = ∑ i, f (b i) := by
  classical
  let h := hermitian_of_real_symmetric (Matrix.diagonal_transpose b)
  have hm : (diagonal b).map Complex.ofReal = diagonal fun i => (b i : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hr : ((diagonal b).map Complex.ofReal).charpoly.roots =
      Multiset.map (fun i => (b i : ℂ)) Finset.univ.val := by
    rw [hm, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hs := congrArg (fun m : Multiset ℂ => (m.map fun z : ℂ => f z.re).sum) hr
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  simpa only [h.roots_charpoly_eq_eigenvalues, Multiset.map_map, Function.comp_apply,
    hcast, Complex.ofReal_re, Finset.sum, spectralSum, symmetricSpectralSum, h] using hs

private def arrowheadSupportIndex (p : ι → Prop) [DecidablePred p] :
    ((Unit ⊕ {i // p i}) ⊕ {i // ¬p i}) ≃ (Unit ⊕ ι) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCompl p))

/-- Peripheral sites with zero coupling contribute their diagonal levels independently. -/
theorem symmetricSpectralSum_arrowhead_supported (f : ℝ → ℝ) (s : ℝ) (b w : ι → ℝ)
    (p : ι → Prop) [DecidablePred p] (hz : ∀ i, ¬p i → w i = 0) :
    let bP (i : {i // p i}) := b i.val
    let wP (i : {i // p i}) := w i.val
    symmetricSpectralSum f (arrowhead s b w w) (arrowhead_transpose s b w w) =
      symmetricSpectralSum f (arrowhead s bP wP wP) (arrowhead_transpose s bP wP wP) +
      ∑ i : {i // ¬p i}, f (b i.val) := by
  dsimp only
  let e := arrowheadSupportIndex p
  let bP (i : {i // p i}) := b i.val
  let wP (i : {i // p i}) := w i.val
  let bN (i : {i // ¬p i}) := b i.val
  let Y := arrowhead s bP wP wP
  have he : (arrowhead s b w w).submatrix e e = fromBlocks Y 0 0 (diagonal bN) := by
    have hzero (i : {i // ¬p i}) : w i.val = 0 := hz i.val i.property
    have hne (i : {i // p i}) (j : {i // ¬p i}) : i.val ≠ j.val := by
      intro h
      exact j.property (h ▸ i.property)
    have hne' (i : {i // ¬p i}) (j : {i // p i}) : i.val ≠ j.val :=
      Ne.symm (hne j i)
    ext i j
    rcases i with (⟨⟩ | i) | i <;> rcases j with (⟨⟩ | j) | j <;>
      simp [e, arrowheadSupportIndex, arrowhead, Y, bP, bN, wP, Matrix.diagonal_apply,
        hzero, hne, hne', Subtype.ext_iff]
  have hchar : (arrowhead s b w w).charpoly = Y.charpoly * (diagonal bN).charpoly := by
    calc
      _ = ((arrowhead s b w w).submatrix e e).charpoly :=
        (Matrix.charpoly_reindex e.symm _).symm
      _ = _ := by rw [he, Matrix.charpoly_fromBlocks_zero₂₁]
  rw [symmetricSpectralSum_eq_add_of_charpoly f _ (arrowhead_transpose s bP wP wP)
    (Matrix.diagonal_transpose bN) hchar, symmetricSpectralSum_diagonal]

/-- Use two arrowheads on the entire environment and subtract its duplicated scalar levels. -/
theorem symmetricSpectralSum_twoEndStar_full (f : ℝ → ℝ) (s : ℝ) (b u v : ι → ℝ)
    (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i, p i → v i = u i) (hn : ∀ i, ¬p i → v i = -u i) :
    let uP (i : ι) := hadamardScale * (u i + v i)
    let uN (i : ι) := hadamardScale * (u i - v i)
    symmetricSpectralSum f (twoEndStar s b u v) (twoEndStar_transpose s b u v) =
      symmetricSpectralSum f (arrowhead s b uP uP) (arrowhead_transpose s b uP uP) +
      symmetricSpectralSum f (arrowhead s b uN uN) (arrowhead_transpose s b uN uN) -
      ∑ i, f (b i) := by
  classical
  dsimp only
  let uP (i : ι) := hadamardScale * (u i + v i)
  let uN (i : ι) := hadamardScale * (u i - v i)
  change _ = symmetricSpectralSum f (arrowhead s b uP uP) _ +
    symmetricSpectralSum f (arrowhead s b uN uN) _ - _
  rw [symmetricSpectralSum_twoEndStar f s b u v p hp hn]
  rw [symmetricSpectralSum_arrowhead_supported f s b uP p (by
    intro i hi
    simp [uP, hn i hi])]
  rw [symmetricSpectralSum_arrowhead_supported f s b uN (fun i => ¬p i) (by
    intro i hi
    simp [uN, hp i (not_not.mp hi)])]
  have hP : (fun i : {i // p i} => uP i.val) =
      fun i => hadamardScale * (u i.val + u i.val) := by
    funext i
    simp [uP, hp i.val i.property]
  have hN : (fun i : {i // ¬p i} => uN i.val) =
      fun i => hadamardScale * (u i.val + u i.val) := by
    funext i
    simp [uN, hn i.val i.property, sub_eq_add_neg]
  simp only [hP, hN]
  have hnn : (∑ i : {i // ¬¬p i}, f (b i.val)) = ∑ i : {i // p i}, f (b i.val) := by
    exact (Equiv.subtypeEquivRight (fun i : ι => not_not (a := p i))).sum_comp
      (fun i : {i // p i} => f (b i.val))
  rw [hnn, ← Fintype.sum_subtype_add_sum_subtype p (fun i => f (b i))]
  ring

end FermionicRenyiAboveOne
