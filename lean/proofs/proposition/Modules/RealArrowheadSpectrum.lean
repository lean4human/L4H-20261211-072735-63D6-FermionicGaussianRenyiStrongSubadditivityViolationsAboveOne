import OccupationPartitions
import Mathlib

open Matrix Polynomial

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_charpoly_roots_match {X : Matrix ι ι ℝ} (hX : X.transpose = X)
    (r : ι → ℝ) (h : X.charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i))) :
    Multiset.map (hermitian_of_real_symmetric hX).eigenvalues Finset.univ.val =
      Multiset.map r Finset.univ.val := by
  have hmap := Matrix.charpoly_map X Complex.ofRealHom
  have hr : (X.map Complex.ofReal).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (r i : ℂ)) := by
    change (X.map Complex.ofRealHom).charpoly = _
    rw [hmap, h]
    change (Polynomial.mapRingHom Complex.ofRealHom) (∏ i, (Polynomial.X - Polynomial.C (r i))) = _
    rw [map_prod]
    simp
  have hr' := congrArg Polynomial.roots hr
  rw [(hermitian_of_real_symmetric hX).roots_charpoly_eq_eigenvalues, Polynomial.roots_prod]
    at hr'
  · have hp := congrArg (Multiset.map Complex.re) hr'
    simpa [Polynomial.roots_X_sub_C, Multiset.map_map, Function.comp_def] using hp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem spectralSum_of_real_charpoly {X : Matrix ι ι ℝ} (hX : X.transpose = X)
    (r : ι → ℝ) (h : X.charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i))) (f : ℝ → ℝ) :
    spectralSum f (X.map Complex.ofReal) (hermitian_of_real_symmetric hX) = ∑ i, f (r i) := by
  have he := congrArg (fun xs : Multiset ℝ => (xs.map f).sum) (real_charpoly_roots_match hX r h)
  simpa only [spectralSum, Multiset.map_map, Function.comp_def, Finset.sum] using he

theorem eigenvalues_of_real_charpoly_mem {X : Matrix ι ι ℝ} (hX : X.transpose = X)
    (r : ι → ℝ) (h : X.charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i))) (i : ι) :
    ∃ j, (hermitian_of_real_symmetric hX).eigenvalues i = r j := by
  have hm : (hermitian_of_real_symmetric hX).eigenvalues i ∈
      Multiset.map (hermitian_of_real_symmetric hX).eigenvalues Finset.univ.val :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [real_charpoly_roots_match hX r h] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  exact ⟨j,hj.symm⟩

end FermionicRenyiAboveOne
