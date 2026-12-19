import OddKernelSeed

open scoped NNReal ENNReal

namespace FerRenyiKernel

/-- Joint real analyticity of the divided-difference kernel near the origin. -/
theorem analyticAt_realSlope_of_germ (h : ℂ → ℂ) (hP : AnalyticAt ℂ h 0) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => dslope (fun x : ℝ => (h (x : ℂ)).re) z.1 z.2) (0, 0) := by
  obtain ⟨_, _, _, hseries⟩ := exists_realSlope_powerSeriesBall_of_germ h hP
  exact hseries.analyticAt

/-- The divided-difference kernel is analytic on a full open neighborhood,
including the diagonal. -/
theorem analyticOnNhd_realSlope_of_germ (h : ℂ → ℂ) (hP : AnalyticAt ℂ h 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, 0) ∈ U ∧
      AnalyticOnNhd ℝ (fun z : ℝ × ℝ => dslope (fun x : ℝ => (h (x : ℂ)).re) z.1 z.2) U := by
  obtain ⟨_, δ, hδ, hseries⟩ := exists_realSlope_powerSeriesBall_of_germ h hP
  exact ⟨_, Metric.isOpen_eball, Metric.mem_eball_self (ENNReal.coe_pos.mpr hδ),
    hseries.analyticOnNhd⟩

end FerRenyiKernel
