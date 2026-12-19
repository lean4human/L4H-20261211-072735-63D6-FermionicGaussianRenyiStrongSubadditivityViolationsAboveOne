import ArrowheadDirectSum
import OccupationPartitions

open Matrix

namespace FermionicRenyiAboveOne

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem symmetricSpectralSum_eq_of_charpoly (f : ℝ → ℝ)
    {X : Matrix ι ι ℝ} (hX : X.transpose = X)
    {Y : Matrix κ κ ℝ} (hY : Y.transpose = Y) (hchar : X.charpoly = Y.charpoly) :
    symmetricSpectralSum f X hX = symmetricSpectralSum f Y hY := by
  have hC : (X.map Complex.ofReal).charpoly = (Y.map Complex.ofReal).charpoly :=
    (Matrix.charpoly_map X Complex.ofRealHom).trans <|
      (congrArg (Polynomial.map Complex.ofRealHom) hchar).trans
        (Matrix.charpoly_map Y Complex.ofRealHom).symm
  have hs := congrArg (fun P : Polynomial ℂ => (P.roots.map fun z : ℂ => f z.re).sum) hC
  have hcast (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  simpa only [(hermitian_of_real_symmetric hX).roots_charpoly_eq_eigenvalues,
    (hermitian_of_real_symmetric hY).roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Function.comp_apply, hcast, Finset.sum, spectralSum, symmetricSpectralSum] using hs

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem transpose_reindex_of_symmetric (e : ι ≃ κ) {X : Matrix ι ι ℝ}
    (hX : X.transpose = X) : (X.reindex e e).transpose = X.reindex e e := by
  ext i j
  exact congrFun (congrFun hX (e.symm i)) (e.symm j)

theorem symmetricSpectralSum_reindex (f : ℝ → ℝ) (e : ι ≃ κ) {X : Matrix ι ι ℝ}
    (hX : X.transpose = X) :
    symmetricSpectralSum f (X.reindex e e) (transpose_reindex_of_symmetric e hX) =
      symmetricSpectralSum f X hX :=
  symmetricSpectralSum_eq_of_charpoly f (transpose_reindex_of_symmetric e hX) hX
    (Matrix.charpoly_reindex e X)

theorem eigenvalue_bounds_reindex (e : ι ≃ κ) {X : Matrix ι ι ℝ}
    (hX : X.transpose = X) {lower upper : ℝ}
    (hBounds : ∀ i, lower ≤ (hermitian_of_real_symmetric hX).eigenvalues i ∧
      (hermitian_of_real_symmetric hX).eigenvalues i ≤ upper) :
    ∀ i, lower ≤ (hermitian_of_real_symmetric (transpose_reindex_of_symmetric e hX)).eigenvalues i ∧
      (hermitian_of_real_symmetric (transpose_reindex_of_symmetric e hX)).eigenvalues i ≤ upper := by
  intro i
  let h := hermitian_of_real_symmetric hX
  let h' := hermitian_of_real_symmetric (transpose_reindex_of_symmetric e hX)
  have hC : ((X.reindex e e).map Complex.ofReal).charpoly = (X.map Complex.ofReal).charpoly :=
    Matrix.charpoly_reindex e (X.map Complex.ofReal)
  have hm : (RCLike.ofReal (h'.eigenvalues i) : ℂ) ∈ ((X.reindex e e).map Complex.ofReal).charpoly.roots := by
    rw [h'.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [hC, h.roots_charpoly_eq_eigenvalues] at hm
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  have he : h.eigenvalues j = h'.eigenvalues i := congrArg Complex.re hj
  change lower ≤ h'.eigenvalues i ∧ h'.eigenvalues i ≤ upper
  exact he ▸ hBounds j

omit [Fintype ι] in
private theorem occupationEntropy_of_compression (α : ℝ) {X : Matrix ι ι ℝ}
    (hX : X.transpose = X) (S : Finset ι) (embed : κ → ι) (hInjective : Function.Injective embed)
    (hRange : ∀ i, i ∈ S ↔ ∃ j, embed j = i)
    {Y : Matrix κ κ ℝ} (hY : Y.transpose = Y) (hCompress : X.submatrix embed embed = Y) :
    occupationEntropy α hX S = symmetricSpectralSum (occupationRenyi α) Y hY := by
  classical
  let equiv : κ ≃ S := Equiv.ofBijective (fun j => ⟨embed j, (hRange _).mpr ⟨j,rfl⟩⟩) ⟨
    fun _ _ h => hInjective (congrArg Subtype.val h),
    fun i => by
      obtain ⟨j, hj⟩ := (hRange _).mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have he : (occupationRestriction X S).reindex equiv.symm equiv.symm = X.submatrix embed embed := rfl
  exact symmetricSpectralSum_eq_of_charpoly (occupationRenyi α)
    (occupationRestriction_transpose hX S) hY <|
      (Matrix.charpoly_reindex equiv.symm (occupationRestriction X S)).symm.trans
        (congrArg Matrix.charpoly (he.trans hCompress))

private def oneEndIndex {n : ℕ} (side : Fin 2) : Unit ⊕ Fin n → Fin 2 ⊕ Fin n
  | .inl _ => .inl side
  | .inr j => .inr j

private theorem oneEndIndex_injective {n : ℕ} (side : Fin 2) :
    Function.Injective (@oneEndIndex n side) := by
  rintro (⟨⟩ | i) (⟨⟩ | j) <;> simp [oneEndIndex]

private theorem twoEndStar_compress_left {n : ℕ} (s : ℝ) (b u v : Fin n → ℝ) :
    (twoEndStar s b u v).submatrix (oneEndIndex 0) (oneEndIndex 0) = arrowhead s b u u := by
  ext x y
  rcases x with (⟨⟩ | i) <;> rcases y with (⟨⟩ | j) <;>
    simp [twoEndStar, oneEndIndex, arrowhead, endCoupling]

private theorem twoEndStar_compress_right {n : ℕ} (s : ℝ) (b u v : Fin n → ℝ) :
    (twoEndStar s b u v).submatrix (oneEndIndex 1) (oneEndIndex 1) = arrowhead s b v v := by
  ext x y
  rcases x with (⟨⟩ | i) <;> rcases y with (⟨⟩ | j) <;>
    simp [twoEndStar, oneEndIndex, arrowhead, endCoupling]

/-- The occupation gaps of the two end modes and the shared middle give the frozen witness. -/
theorem violatesAt_of_twoEndStar (α s : ℝ) {n : ℕ} (hn : 0 < n) (b u v : Fin n → ℝ)
    (hBounds : ∀ i, 0 ≤ (hermitian_of_real_symmetric (twoEndStar_transpose s b u v)).eigenvalues i ∧
      (hermitian_of_real_symmetric (twoEndStar_transpose s b u v)).eigenvalues i ≤ 1)
    (hgap :
      symmetricSpectralSum (occupationRenyi α) (arrowhead s b u u) (arrowhead_transpose s b u u) +
      symmetricSpectralSum (occupationRenyi α) (arrowhead s b v v) (arrowhead_transpose s b v v) -
      symmetricSpectralSum (occupationRenyi α) (twoEndStar s b u v) (twoEndStar_transpose s b u v) -
      (∑ i, occupationRenyi α (b i)) < 0) : ViolatesAt α := by
  classical
  let e : Fin 2 ⊕ Fin n ≃ Fin (n+2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  let M := twoEndStar s b u v
  let X := M.reindex e e
  let hX := transpose_reindex_of_symmetric e (twoEndStar_transpose s b u v)
  let left := e (Sum.inl 0)
  let right := e (Sum.inl 1)
  let middle (j : Fin n) := e (Sum.inr j)
  let A : Finset (Fin (n+2)) := {left}
  let C : Finset (Fin (n+2)) := {right}
  let B : Finset (Fin (n+2)) := Finset.univ.image middle
  have hA : ∀ i, i ∈ A ↔ i = left := fun _ => Finset.mem_singleton
  have hC : ∀ i, i ∈ C ↔ i = right := fun _ => Finset.mem_singleton
  have hB : ∀ i, i ∈ B ↔ ∃ j, middle j = i := by intro i; simp [B]
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, hj'⟩ := (hB i).mp hj
    have he := e.injective (hj'.trans ((hA i).mp hi))
    cases he
  have hdisjAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have he := e.injective (((hA i).mp hi).symm.trans ((hC i).mp hj))
    simp at he
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, hj'⟩ := (hB i).mp hi
    have he := e.injective (hj'.trans ((hC i).mp hj))
    cases he
  have hAll : A ∪ B ∪ C = Finset.univ := by
    ext i
    simp only [Finset.mem_union, hA, hB, hC, Finset.mem_univ, iff_true]
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases j with j | j
    · fin_cases j <;> simp [left, right]
    · exact Or.inl (Or.inr ⟨j,rfl⟩)
  have hrangeAB (i) : i ∈ A ∪ B ↔ ∃ j : Unit ⊕ Fin n, e (oneEndIndex 0 j) = i := by
    simp [Finset.mem_union, hA, hB, left, middle, Sum.exists, oneEndIndex, eq_comm]
  have hrangeBC (i) : i ∈ B ∪ C ↔ ∃ j : Unit ⊕ Fin n, e (oneEndIndex 1 j) = i := by
    simp [Finset.mem_union, hB, hC, right, middle, Sum.exists, oneEndIndex, eq_comm, or_comm]
  have hcompress {σ : Type} (embed : σ → Fin 2 ⊕ Fin n) :
      X.submatrix (e ∘ embed) (e ∘ embed) = M.submatrix embed embed := by
    ext i j
    simp [X, Matrix.reindex_apply]
  have hAB := occupationEntropy_of_compression α hX (A ∪ B) (e ∘ oneEndIndex 0)
    (e.injective.comp (oneEndIndex_injective 0)) hrangeAB (arrowhead_transpose s b u u)
    ((hcompress (oneEndIndex 0)).trans (twoEndStar_compress_left s b u v))
  have hBC := occupationEntropy_of_compression α hX (B ∪ C) (e ∘ oneEndIndex 1)
    (e.injective.comp (oneEndIndex_injective 1)) hrangeBC (arrowhead_transpose s b v v)
    ((hcompress (oneEndIndex 1)).trans (twoEndStar_compress_right s b u v))
  have hABC : occupationEntropy α hX (A ∪ B ∪ C) =
      symmetricSpectralSum (occupationRenyi α) M (twoEndStar_transpose s b u v) :=
    occupationEntropy_of_compression α hX (A ∪ B ∪ C) e e.injective
      (fun i => by rw [hAll]; simp [e.surjective i]) (twoEndStar_transpose s b u v)
      ((hcompress id).trans rfl)
  have hS_B : occupationEntropy α hX B = ∑ i, occupationRenyi α (b i) := by
    rw [occupationEntropy_of_compression α hX B middle (e.injective.comp Sum.inr_injective)
      hB (Matrix.diagonal_transpose b) ((hcompress Sum.inr).trans rfl),
      symmetricSpectralSum_diagonal]
  apply violatesAt_of_occupation α hX (eigenvalue_bounds_reindex e (twoEndStar_transpose s b u v) hBounds)
    ⟨left, (hA left).mpr rfl⟩ ⟨middle ⟨0,hn⟩, (hB _).mpr ⟨⟨0,hn⟩,rfl⟩⟩
    ⟨right, (hC right).mpr rfl⟩ hdisjAB hdisjAC hdisjBC hAll
  rw [hAB, hBC, hABC, hS_B]
  exact hgap

end FermionicRenyiAboveOne
