import BinaryRenyiDerivative
import ImaginaryRenyiSign

open Complex

namespace FermionicRenyiAboveOne

noncomputable def complexDen (α : ℝ) (z : ℂ) : ℂ :=
  z^(α : ℂ) + (1-z)^(α : ℂ)

noncomputable def complexDerivative (α : ℝ) (z : ℂ) : ℂ :=
  ((α : ℂ)/(1-(α : ℂ))) * (z^((α-1 : ℝ) : ℂ) - (1-z)^((α-1 : ℝ) : ℂ)) / complexDen α z

theorem complexDerivative_ofReal (α x : ℝ) (h₁ : 0 ≤ x) (h₂ : x ≤ 1) :
    complexDerivative α (x : ℂ) = (binaryRenyiDerivative α x : ℂ) := by
  unfold complexDerivative complexDen binaryRenyiDerivative
  have h : (1 : ℂ) - (x : ℂ) = ((1-x : ℝ) : ℂ) := by push_cast; rfl
  rw [h, ← Complex.ofReal_cpow h₁, ← Complex.ofReal_cpow h₁,
    ← Complex.ofReal_cpow (sub_nonneg.mpr h₂), ← Complex.ofReal_cpow (sub_nonneg.mpr h₂)]
  push_cast
  rfl

theorem analytic_cpow_strip (α : ℝ) (z : ℂ) (h₁ : 0 < z.re) (h₂ : z.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => z^(α : ℂ)) z ∧
      AnalyticAt ℂ (fun z : ℂ => (1-z)^(α : ℂ)) z := by
  have hZ : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
  have hL : AnalyticAt ℂ (fun z : ℂ => 1-z) z := analyticAt_const.sub hZ
  have h₁' : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl h₁)
  have h₂' : (1-z) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simp [sub_pos.mpr h₂]))
  exact ⟨hZ.cpow analyticAt_const h₁', hL.cpow analyticAt_const h₂'⟩

theorem complexDerivative_analytic (α : ℝ) (z : ℂ)
    (h₁ : 0 < z.re) (h₂ : z.re < 1) (hd : complexDen α z ≠ 0) :
    AnalyticAt ℂ (complexDerivative α) z := by
  obtain ⟨hp,hq⟩ := analytic_cpow_strip (α-1) z h₁ h₂
  obtain ⟨hr,hs⟩ := analytic_cpow_strip α z h₁ h₂
  exact (analyticAt_const.mul (hp.sub hq)).div (hr.add hs) hd

end FermionicRenyiAboveOne
