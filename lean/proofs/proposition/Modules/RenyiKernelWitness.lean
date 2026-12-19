import DistinctKernelNodes

open Matrix

namespace FermionicRenyiAboveOne

theorem real_dslope_comm (f : ℝ → ℝ) (x y : ℝ) : dslope f x y = dslope f y x := by
  by_cases h : x = y
  · subst y
    rfl
  · rw [dslope_of_ne f (Ne.symm h), dslope_of_ne f h, slope_comm f x y]

/-- Choose distinct noncentral nodes and a strict quadratic witness of the
    finite divided-difference obstruction. -/
theorem centeredRenyi_quad_negative (α : ℝ) (hα : 1 < α) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (xs w : Fin n → ℝ), Function.Injective xs ∧
      (∀ i, xs i ≠ 0 ∧ |xs i| < δ) ∧
      (∑ i, ∑ j, w i * w j * dslope (centeredRealDifference α) (xs i) (xs j)) < 0 := by
  obtain ⟨n,xs,hi,hxs,hn⟩ := centeredRealDifference_has_negative_distinct_nodes α hα δ hδ
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => dslope (centeredRealDifference α) (xs i) (xs j)
  have hk : K.IsHermitian := Matrix.IsHermitian.ext (fun i j => by
    change star (dslope (centeredRealDifference α) (xs j) (xs i)) =
      dslope (centeredRealDifference α) (xs i) (xs j)
    rw [star_trivial, real_dslope_comm])
  have hF : ¬ ∀ w, 0 ≤ star w ⬝ᵥ (K *ᵥ w) :=
    fun h => hn (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hk,h⟩)
  push Not at hF
  obtain ⟨w,hw⟩ := hF
  refine ⟨n,xs,w,hi,hxs,?_⟩
  have he : (∑ i, ∑ j, w i*w j*dslope (centeredRealDifference α) (xs i) (xs j)) =
        star w ⬝ᵥ (K *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, K, Matrix.of_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact hw

/-- Shift the distinct nodes into the physical occupation interval. -/
theorem binaryRenyi_kernel_witness (α : ℝ) (hα : 1 < α) :
    ∃ (n : ℕ) (b w : Fin n → ℝ), Function.Injective b ∧
      (∀ i, 0 < b i ∧ b i < 1 ∧ b i ≠ 1/2) ∧
      (∑ i, ∑ j, w i*w j*dslope (centeredRealDifference α) (b i-1/2) (b j-1/2)) < 0 := by
  obtain ⟨n,xs,w,hxi,hx,hw⟩ := centeredRenyi_quad_negative α hα (1/4) (by norm_num)
  let b := fun i => 1/2 + xs i
  refine ⟨n,b,w,fun _ _ h => hxi (add_left_cancel h), ?_,?_⟩
  · intro i
    obtain ⟨hn,hb⟩ := hx i
    obtain ⟨hl,hu⟩ := abs_lt.mp hb
    dsimp [b]
    refine ⟨by linarith,by linarith,?_⟩
    intro he
    exact hn (by linarith)
  · have hb (i : Fin n) : b i - 1/2 = xs i := by dsimp only [b]; ring
    simpa only [hb] using hw

end FermionicRenyiAboveOne
