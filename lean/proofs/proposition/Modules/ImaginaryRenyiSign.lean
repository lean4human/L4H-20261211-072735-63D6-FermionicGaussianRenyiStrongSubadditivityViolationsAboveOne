import Mathlib

namespace FermionicRenyiAboveOne

/-- Numerator controlling the imaginary-axis sign of the centered Rényi
    divided difference below its first pole. -/
noncomputable def imaginaryNumerator (α θ : ℝ) : ℝ :=
  (α-1) * Real.sin θ * Real.cos (α*θ) - (Real.cos θ)^2 * Real.sin ((α-1)*θ)

theorem imaginaryNumerator_continuous (α : ℝ) : Continuous (imaginaryNumerator α) := by
  unfold imaginaryNumerator
  fun_prop

/-- The pole yields a strict negative kernel diagonal already on its
    regular side. The angle can be chosen below the pole. -/
theorem exists_negative_imaginaryNumerator (α : ℝ) (hα : 1 < α) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi/(2*α) ∧ imaginaryNumerator α θ < 0 := by
  let γ := Real.pi / (2*α)
  have hαpos : 0 < α := by linarith
  have hγ : 0 < γ := div_pos Real.pi_pos (by positivity)
  have hm : α * γ = Real.pi/2 := by
    dsimp [γ]
    field_simp
  have hs : γ < Real.pi/2 := by nlinarith
  have hbetter : 0 < (α-1)*γ ∧ (α-1)*γ < Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin ((α-1)*γ) := Real.sin_pos_of_pos_of_lt_pi hbetter.1 hbetter.2
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hs⟩
  have nγ : imaginaryNumerator α γ < 0 := by
    unfold imaginaryNumerator
    rw [hm, Real.cos_pi_div_two, mul_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos (pow_pos hcos 2) hsin)
  have hop : IsOpen {θ : ℝ | imaginaryNumerator α θ < 0} :=
    isOpen_lt (imaginaryNumerator_continuous α) continuous_const
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hop γ nγ
  let θ := γ - min δ γ / 2
  have hv : 0 < min δ γ := lt_min hδ hγ
  have hp : min δ γ ≤ γ := min_le_right _ _
  have hd : min δ γ ≤ δ := min_le_left _ _
  have hclose : θ ∈ Metric.ball γ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hn : θ - γ ≤ 0 := by dsimp [θ]; linarith
    rw [abs_of_nonpos hn]
    dsimp [θ]
    linarith
  exact ⟨θ, by dsimp [θ]; linarith, by change θ < γ; dsimp [θ]; linarith, hsub hclose⟩

theorem cos_alpha_angle_pos (α θ : ℝ) (hα : 1 < α)
    (hθ : 0 < θ) (hpole : θ < Real.pi/(2*α)) :
    0 < Real.cos (α*θ) := by
  have hαpos : 0 < α := by linarith
  have hαγ : α*(Real.pi/(2*α)) = Real.pi/2 := by field_simp
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have := mul_pos hαpos hθ
    linarith [Real.pi_pos]
  · rw [← hαγ]
    exact mul_lt_mul_of_pos_left hpole hαpos

end FermionicRenyiAboveOne
