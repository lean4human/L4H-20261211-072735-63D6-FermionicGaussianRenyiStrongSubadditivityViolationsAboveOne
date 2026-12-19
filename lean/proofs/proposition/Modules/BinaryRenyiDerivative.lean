import Mathlib
import MajoranaOccupation

namespace FermionicRenyiAboveOne

noncomputable def binaryRenyiDerivative (α x : ℝ) : ℝ :=
  (α/(1-α)) * (x^(α-1) - (1-x)^(α-1)) / (x^α + (1-x)^α)

theorem binaryRenyi_hasDerivAt (α x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (occupationRenyi α) (binaryRenyiDerivative α x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y^α) (α*x^(α-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h₂ : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
    · rfl
    · norm_num
  have h₃ := (Real.hasDerivAt_rpow_const (x := 1-x) (p := α)
    (Or.inl (sub_pos.mpr hx₁).ne')).comp x h₂
  have hpos : 0 < x^α + (1-x)^α :=
    add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (sub_pos.mpr hx₁) _)
  convert (((h₁.add h₃).log (ne_of_gt hpos)).div_const (1-α)) using 1
  · rfl
  · unfold binaryRenyiDerivative
    simp only [Pi.add_apply, Function.comp_apply]
    ring

theorem binaryRenyiDerivative_center (α : ℝ) : binaryRenyiDerivative α (1/2) = 0 := by
  unfold binaryRenyiDerivative
  rw [show (1 : ℝ)-(1/2)=1/2 by norm_num, sub_self, mul_zero, zero_div]

theorem binaryRenyiDerivative_hasDerivAt_center (α : ℝ) (hα : 1 < α) :
    HasDerivAt (binaryRenyiDerivative α) (-4 * α) (1/2) := by
  let x : ℝ := 1/2
  have hx : 0 < x := by norm_num [x]
  have hs : 1-x = x := by norm_num [x]
  have ha : α ≠ 1 := ne_of_gt hα
  have h₁ (r : ℝ) : HasDerivAt (fun y : ℝ => y^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h₂ : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
    · rfl
    · norm_num
  have h₃ (r : ℝ) :=
    (Real.hasDerivAt_rpow_const (x := 1-x) (p := r)
      (Or.inl (by rw [hs]; exact hx.ne'))).comp x h₂
  have hnz : x^α+(1-x)^α ≠ 0 := by
    rw [hs]
    exact (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)).ne'
  have hd := ((h₁ (α-1)).sub (h₃ (α-1))).const_mul (α/(1-α))
  have hq := hd.div ((h₁ α).add (h₃ α)) hnz
  convert hq using 1
  · rfl
  · have he : x ^ ((α-1)-1) = x^α * x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hfour : x^(-2 : ℝ) = 4 := by
      rw [Real.rpow_neg (le_of_lt hx), Real.rpow_two]
      norm_num [x]
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    rw [hs, he, hfour, sub_self]
    have hp := (Real.rpow_pos_of_pos hx α).ne'
    field_simp [hp, sub_ne_zero.mpr (Ne.symm ha)]
    ring

end FermionicRenyiAboveOne
