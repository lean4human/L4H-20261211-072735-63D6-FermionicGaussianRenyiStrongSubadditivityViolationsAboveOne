import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ α : ℝ, 1 < α →
      ∃ (n : ℕ) (Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
        (A B C : Finset (Fin n)),
        let H : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
          Complex.I • Γ.map Complex.ofReal
        Γ.transpose = -Γ ∧
          ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) - H).PosSemidef ∧
          A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
          Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
          A ∪ B ∪ C = Finset.univ ∧
          let S := fun X : Finset (Fin n) =>
            let sub := H.submatrix
              (fun p : {j : Fin n × Fin 2 // j.1 ∈ X} => p.val)
              (fun p : {j : Fin n × Fin 2 // j.1 ∈ X} => p.val)
            if h : sub.IsHermitian then
              (1 / 2 : ℝ) * ∑ j,
                let t := h.eigenvalues j
                Real.log (Real.rpow ((1 + t) / 2) α + Real.rpow ((1 - t) / 2) α) /
                  (1 - α)
            else 0
          S (A ∪ B) + S (B ∪ C) - S (A ∪ B ∪ C) - S B < 0
