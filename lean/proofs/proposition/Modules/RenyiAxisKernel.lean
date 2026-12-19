import RenyiPolar
import KernelTaylorExpansion

open Set

namespace FermionicRenyiAboveOne

def axisInterval (α : ℝ) : Set ℝ := Ioo 0 (Real.pi/(2*α))

noncomputable def axisKernel (α θ η : ℝ) : ℝ :=
  (axisValue α θ + axisValue α η) / (axisHeight θ + axisHeight η)

theorem axisInterval_bound (α : ℝ) (hα : 1 < α) :
    Real.pi/(2*α) < Real.pi/2 := by
  have ha : 0 < α := by linarith
  have h₁ : α * (Real.pi/(2*α)) = Real.pi/2 := by field_simp
  have h₂ : 0 < Real.pi/(2*α) := by positivity
  nlinarith

theorem axisHeight_pos (α : ℝ) (hα : 1 < α) {θ : ℝ} (hθ : θ ∈ axisInterval α) :
    0 < axisHeight θ := by
  rcases hθ with ⟨hθ₁,hθ₂⟩
  have ht := hθ₂.trans (axisInterval_bound α hα)
  apply mul_pos (axisRadius_pos _ (by rwa [abs_of_pos hθ₁]))
  exact Real.sin_pos_of_pos_of_lt_pi hθ₁ (by linarith [Real.pi_pos])

theorem axisRadius_analytic (θ : ℝ) (hθ : |θ| < Real.pi/2) :
    AnalyticAt ℝ axisRadius θ := by
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  unfold axisRadius
  exact analyticAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hc.ne')

theorem axisHeight_analytic (θ : ℝ) (hθ : |θ| < Real.pi/2) :
    AnalyticAt ℝ axisHeight θ :=
  (axisRadius_analytic θ hθ).mul (by fun_prop)

theorem axisValue_analytic (α θ : ℝ) (hα : 1 < α) (hθ : θ ∈ axisInterval α) :
    AnalyticAt ℝ (axisValue α) θ := by
  have ht : |θ| < Real.pi/2 := by
    rw [abs_of_pos hθ.1]
    exact hθ.2.trans (axisInterval_bound α hα)
  have hh := axisHeight_analytic θ ht
  have hr := axisRadius_analytic θ ht
  have hp := axisHeight_pos α hα hθ
  have hc := cos_alpha_angle_pos α θ hα hθ.1 hθ.2
  have hn : AnalyticAt ℝ (fun u => (α/(1-α))*Real.sin ((α-1)*u)) θ := by fun_prop
  have hd : AnalyticAt ℝ (fun u => axisRadius u * Real.cos (α*u)) θ :=
    hr.mul (by fun_prop)
  have hq := hn.div hd (mul_ne_zero (axisRadius_pos θ ht).ne' hc.ne')
  exact (hq.add (analyticAt_const.mul hh)).div (hh.pow 2) (pow_ne_zero 2 hp.ne')

theorem axisKernel_analytic (α : ℝ) (hα : 1 < α) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ => axisKernel α p.1 p.2)
      (axisInterval α ×ˢ axisInterval α) := by
  rintro ⟨θ,η⟩ ⟨hθ,hη⟩
  have ht : |θ| < Real.pi/2 := by rw [abs_of_pos hθ.1]; exact hθ.2.trans (axisInterval_bound α hα)
  have he : |η| < Real.pi/2 := by rw [abs_of_pos hη.1]; exact hη.2.trans (axisInterval_bound α hα)
  have h : 0 < axisHeight θ + axisHeight η :=
    add_pos (axisHeight_pos α hα hθ) (axisHeight_pos α hα hη)
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (θ,η) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (θ,η) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  exact (((axisValue_analytic α θ hα hθ).comp h₁).add
    ((axisValue_analytic α η hα hη).comp h₂)).div
    (((axisHeight_analytic θ ht).comp h₁).add ((axisHeight_analytic η he).comp h₂)) h.ne'

theorem axisKernel_has_negative_diagonal (α : ℝ) (hα : 1 < α) :
    ∃ θ ∈ axisInterval α, axisKernel α θ θ < 0 := by
  obtain ⟨θ,hpos,hbound,hn⟩ := centeredDifference_negative_axis α hα
  have hθ : θ ∈ axisInterval α := ⟨hpos,hbound⟩
  have ht : |θ| < Real.pi/2 := by rw [abs_of_pos hpos]; exact hbound.trans (axisInterval_bound α hα)
  have hc := cos_alpha_angle_pos α θ hα hpos hbound
  rw [centeredDifference_axisValue α θ ht hpos hc.ne'] at hn
  exact ⟨θ, hθ, div_neg_of_neg_of_pos (add_neg hn hn)
    (add_pos (axisHeight_pos α hα hθ) (axisHeight_pos α hα hθ))⟩

/-- The concrete imaginary-axis kernel has no positive open seed below its
    first pole. Its failure follows from propagation and the explicit sign. -/
theorem axisKernel_no_positive_open_seed (α : ℝ) (hα : 1 < α) :
    ¬ ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ axisInterval α ∧
      FerRenyiKernel.PositiveOn (axisKernel α) U := by
  intro hseed
  have h := FerRenyiKernel.diagonal_nonneg_on_open_connected (axisKernel α) (axisInterval α)
    isOpen_Ioo (convex_Ioo _ _).isPreconnected (axisKernel_analytic α hα) hseed
  obtain ⟨θ,hθ,hn⟩ := axisKernel_has_negative_diagonal α hα
  exact (not_lt_of_ge (h θ hθ)) hn

end FermionicRenyiAboveOne
