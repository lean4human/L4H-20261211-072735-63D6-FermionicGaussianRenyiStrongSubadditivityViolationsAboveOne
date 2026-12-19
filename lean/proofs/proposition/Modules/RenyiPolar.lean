import ComplexRenyiDerivative

namespace FermionicRenyiAboveOne

open Complex

noncomputable def polar (r θ : ℝ) : ℂ :=
  (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ)*I)

theorem polar_re (r θ : ℝ) : (polar r θ).re = r * Real.cos θ := by
  simp only [polar, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem polar_im (r θ : ℝ) : (polar r θ).im = r * Real.sin θ := by
  simp only [polar, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]

theorem polar_cpow (r θ a : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (polar r θ)^(a : ℂ) = polar (r^a) (a*θ) := by
  have hn : ‖polar r θ‖ = r := by
    unfold polar
    rw [Complex.ofReal_cos, Complex.ofReal_sin, norm_mul, Complex.norm_of_nonneg hr.le,
      Complex.norm_cos_add_sin_mul_I, mul_one]
  have hne : polar r θ ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact hr.ne' hn.symm
  have ha : (polar r θ).arg = θ := by
    simpa only [polar, Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.arg_mul_cos_add_sin_mul_I hr hθ
  have hl : Complex.log (polar r θ) = (Real.log r : ℂ) + (θ : ℂ)*I := by
    apply Complex.ext
    · rw [Complex.log_re, hn]
      simp
    · rw [Complex.log_im, ha]
      simp
  rw [Complex.cpow_def, ite_eq_right hne, hl, add_mul, Complex.exp_add]
  have hreal : Complex.exp ((Real.log r : ℂ)*(a : ℂ)) = ((r^a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hr]
  have hi : (θ : ℂ)*I*(a : ℂ) = ((a*θ : ℝ) : ℂ)*I := by push_cast; ring
  rw [hreal, hi, Complex.exp_mul_I]
  simp only [polar, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Parametrize the line through the entropy symmetry point at angle `θ`. -/
noncomputable def axisRadius (θ : ℝ) : ℝ := 1/(2*Real.cos θ)

noncomputable def axisPoint (θ : ℝ) : ℂ := polar (axisRadius θ) θ

theorem axisRadius_pos (θ : ℝ) (hθ : |θ| < Real.pi/2) :
    0 < axisRadius θ := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hθ
  exact div_pos one_pos (mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨hl,hr⟩))

theorem axisPoint_re (θ : ℝ) (hθ : |θ| < Real.pi/2) : (axisPoint θ).re = 1/2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hθ
  have hc := Real.cos_pos_of_mem_Ioo ⟨hl,hr⟩
  unfold axisPoint axisRadius
  rw [polar_re]
  field_simp

theorem one_sub_axisPoint (θ : ℝ) (hθ : |θ| < Real.pi/2) :
    1-axisPoint θ = polar (axisRadius θ) (-θ) := by
  have hz := axisPoint_re θ hθ
  have hh : (polar (axisRadius θ) (-θ)).re = 1/2 := by
    unfold axisPoint at hz
    simpa only [polar_re, Real.cos_neg] using hz
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, hz, hh]
    norm_num
  · simp only [axisPoint, Complex.sub_im, Complex.one_im, polar_im, Real.sin_neg]
    ring

theorem power_sum_axis (a θ : ℝ) (hθ : |θ| < Real.pi/2) :
    complexDen a (axisPoint θ) = ((2*(axisRadius θ)^a*Real.cos (a*θ) : ℝ) : ℂ) := by
  have hr := axisRadius_pos θ hθ
  obtain ⟨hal,har⟩ := abs_lt.mp hθ
  have hp : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hm : -θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  unfold complexDen
  rw [one_sub_axisPoint θ hθ]
  change (polar (axisRadius θ) θ)^(a : ℂ) + (polar (axisRadius θ) (-θ))^(a : ℂ) = _
  rw [polar_cpow _ _ _ hr hp, polar_cpow _ _ _ hr hm, mul_neg]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, polar_re, Real.cos_neg]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, polar_im, Real.sin_neg]
    ring


theorem power_diff_axis (a θ : ℝ) (hθ : |θ| < Real.pi/2) :
    (axisPoint θ)^(a : ℂ) - (1-axisPoint θ)^(a : ℂ) =
      ((2*(axisRadius θ)^a*Real.sin (a*θ) : ℝ) : ℂ)*I := by
  have hr := axisRadius_pos θ hθ
  obtain ⟨hal,har⟩ := abs_lt.mp hθ
  have hp : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hm : -θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [one_sub_axisPoint θ hθ]
  change (polar (axisRadius θ) θ)^(a : ℂ) - (polar (axisRadius θ) (-θ))^(a : ℂ) = _
  rw [polar_cpow _ _ _ hr hp, polar_cpow _ _ _ hr hm, mul_neg]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, polar_re, Real.cos_neg, sub_self]
  · simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, polar_im, Real.sin_neg]
    ring

theorem complexDen_positive_axis (α θ : ℝ) (hα : 1 < α) (hθ : 0 < θ)
    (hbound : θ < Real.pi/(2*α)) : 0 < (complexDen α (axisPoint θ)).re := by
  have hαp : 0 < α := by linarith
  have hprod : α * (Real.pi/(2*α)) = Real.pi/2 := by field_simp
  have hm : Real.pi/(2*α) < Real.pi/2 := by nlinarith [div_pos Real.pi_pos (mul_pos (by norm_num : 0 < (2:ℝ)) hαp)]
  have habs : |θ| < Real.pi/2 := by rw [abs_of_pos hθ]; exact hbound.trans hm
  rw [power_sum_axis α θ habs, Complex.ofReal_re]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (axisRadius_pos θ habs) _))
    (cos_alpha_angle_pos α θ hα hθ hbound)

theorem complexRenyi_first_pole (α : ℝ) (hα : 1 < α) :
    let z := axisPoint (Real.pi/(2*α))
    complexDen α z = 0 ∧ z^((α-1 : ℝ) : ℂ) - (1-z)^((α-1 : ℝ) : ℂ) ≠ 0 := by
  intro z
  let θ := Real.pi/(2*α)
  have hαp : 0 < α := by linarith
  have hθ : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hprod : α*θ = Real.pi/2 := by dsimp [θ]; field_simp
  have habs : |θ| < Real.pi/2 := by rw [abs_of_pos hθ]; nlinarith
  have hsin : 0 < Real.sin ((α-1)*θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  change complexDen α (axisPoint θ) = 0 ∧
    (axisPoint θ)^((α-1 : ℝ) : ℂ) - (1-axisPoint θ)^((α-1 : ℝ) : ℂ) ≠ 0
  constructor
  · rw [power_sum_axis α θ habs, hprod, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]
  · rw [power_diff_axis (α-1) θ habs]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (axisRadius_pos θ habs) _)) hsin).ne') Complex.I_ne_zero


theorem complexDerivative_axis (α θ : ℝ) (hθ : |θ| < Real.pi/2)
    (_hcos : Real.cos (α*θ) ≠ 0) :
    complexDerivative α (axisPoint θ) =
      (((α/(1-α)) * Real.sin ((α-1)*θ) / (axisRadius θ * Real.cos (α*θ)) : ℝ) : ℂ)*I := by
  have hr := axisRadius_pos θ hθ
  have hp := (Real.rpow_pos_of_pos hr α).ne'
  have he : (axisRadius θ)^(α-1) = (axisRadius θ)^α / axisRadius θ := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  unfold complexDerivative
  rw [power_sum_axis α θ hθ, power_diff_axis (α-1) θ hθ, he]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr hp,
    Complex.ofReal_ne_zero.mpr _hcos]

/-- Center the divided difference at (1/2), subtracting the linear Taylor
    term of the entropy derivative. Its value at the center is filled by the
    analytic extension in the application. -/
noncomputable def centeredDifference (α : ℝ) (z : ℂ) : ℂ :=
  -(complexDerivative α z + (4*(α : ℂ))*(z-(1/2 : ℂ))) / (z-(1/2 : ℂ))^2

noncomputable def axisHeight (θ : ℝ) : ℝ := axisRadius θ * Real.sin θ

noncomputable def axisValue (α θ : ℝ) : ℝ :=
  ((α/(1-α)) * Real.sin ((α-1)*θ) / (axisRadius θ * Real.cos (α*θ)) +
    4*α*axisHeight θ) / (axisHeight θ)^2

theorem centeredDifference_axisValue (α θ : ℝ) (ht : |θ| < Real.pi/2)
    (hpos : 0 < θ) (hc : Real.cos (α*θ) ≠ 0) :
    (centeredDifference α (axisPoint θ)).im = axisValue α θ := by
  have hr := axisRadius_pos θ ht
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos (by
    rw [abs_of_pos hpos] at ht
    linarith [Real.pi_pos])
  have hy : 0 < axisHeight θ := mul_pos hr hsin
  have hx : axisPoint θ - (1/2 : ℂ) = (axisHeight θ : ℂ)*I := by
    apply Complex.ext
    · rw [Complex.sub_re, axisPoint_re θ ht, Complex.mul_I_re]
      norm_num
    · rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
      simp [axisPoint, polar_im, axisHeight]
  have hformula : centeredDifference α (axisPoint θ) = (axisValue α θ : ℂ)*I := by
    unfold centeredDifference axisValue
    rw [hx, complexDerivative_axis α θ ht hc]
    push_cast
    rw [mul_pow, Complex.I_sq, mul_neg_one]
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  rw [hformula, Complex.mul_I_im, Complex.ofReal_re]

theorem centeredDifference_negative_axis (α : ℝ) (hα : 1 < α) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi/(2*α) ∧ (centeredDifference α (axisPoint θ)).im < 0 := by
  obtain ⟨θ,hpos,hbound,hn⟩ := exists_negative_imaginaryNumerator α hα
  refine ⟨θ,hpos,hbound,?_⟩
  have hαp : 0 < α := by linarith
  have hα₁ : 0 < α-1 := by linarith
  have hm : Real.pi/(2*α) < Real.pi/2 := by
    have hprod : α * (Real.pi/(2*α)) = Real.pi/2 := by field_simp
    have hp : 0 < Real.pi/(2*α) := by positivity
    nlinarith
  have ht : |θ| < Real.pi/2 := by
    rw [abs_of_pos hpos]
    exact hbound.trans hm
  have hr := axisRadius_pos θ ht
  have hc := cos_alpha_angle_pos α θ hα hpos hbound
  have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  let y := axisHeight θ
  have hy : 0 < y := mul_pos hr hsin
  let d := (α/(1-α)) * Real.sin ((α-1)*θ) / (axisRadius θ * Real.cos (α*θ))
  rw [centeredDifference_axisValue α θ ht hpos hc.ne']
  change (d + 4*α*y)/y^2 < 0
  apply div_neg_of_neg_of_pos _ (pow_pos hy 2)
  have hkey :
      (d+4*α*y) * ((α-1) * axisRadius θ * Real.cos (α*θ) * (Real.cos θ)^2) =
        α * imaginaryNumerator α θ := by
    dsimp only [d,y,axisHeight,axisRadius,imaginaryNumerator]
    field_simp [hcos.ne', hc.ne', sub_ne_zero.mpr (ne_of_lt hα)]
    ring
  have hp : 0 < (α-1) * axisRadius θ * Real.cos (α*θ) * (Real.cos θ)^2 :=
    mul_pos (mul_pos (mul_pos hα₁ hr) hc) (pow_pos hcos 2)
  have hneg := mul_neg_of_pos_of_neg hαp hn
  rw [← hkey] at hneg
  by_contra! hnon
  exact (not_lt_of_ge (mul_nonneg hnon hp.le)) hneg

end FermionicRenyiAboveOne
