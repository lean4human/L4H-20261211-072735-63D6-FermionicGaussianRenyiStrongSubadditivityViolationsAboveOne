import ArrowheadRootTaylor
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centered second divided difference of the first derivative. -/
noncomputable def centeredTaylorRemainder (g : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (g x - g s - (x - s) * deriv g s) / (x - s) ^ 2

theorem deriv_centeredTaylorRemainder (g : ℝ → ℝ) (s x : ℝ)
    (hx : x ≠ s) (hg : DifferentiableAt ℝ g x) :
    deriv (centeredTaylorRemainder g s) x =
      (deriv g x + deriv g s) / (x - s) ^ 2 -
        2 * (g x - g s) / (x - s) ^ 3 := by
  have hn := (hg.hasDerivAt.sub_const (g s)).sub
    (((hasDerivAt_id x).sub_const s).mul_const (deriv g s))
  have h := (hn.div (((hasDerivAt_id x).sub_const s).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr hx))).deriv
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, one_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at h
  calc
    _ = _ := h
    _ = _ := by
      field_simp [sub_ne_zero.mpr hx]
      ring

/-- The coefficient of the squared parameter in the entropy trace. The four
root coefficients are the exact expressions in ArrowheadRootTaylor. -/
noncomputable def arrowheadTraceSecond (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ)
    (p : ι → ℝ) : ℝ :=
  let a := ∑ i, p i / (s - b i)
  let q := a * ∑ i, -p i / (s - b i) ^ 2
  g s * q + deriv g s / 2 * a ^ 2 +
    ∑ i,
      let aᵢ := p i / (b i - s)
      let qᵢ := p i * ((∑ j ∈ Finset.univ.erase i, p j / (b i - b j)) - aᵢ) / (b i - s) ^ 2
      g (b i) * qᵢ + deriv g (b i) / 2 * aᵢ ^ 2

private noncomputable def centralTerm (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (i j : ι) : ℝ :=
  g s / ((b i - s) * (b j - s) ^ 2) +
    deriv g s / (2 * (b i - s) * (b j - s))

private noncomputable def peripheralTerm (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (i j : ι) : ℝ :=
  if i = j then deriv g (b i) / (2 * (b i - s) ^ 2) - g (b i) / (b i - s) ^ 3
  else g (b i) / ((b i - s) ^ 2 * (b i - b j))

private noncomputable def orderedCoefficient (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (i j : ι) : ℝ :=
  centralTerm s b g i j + peripheralTerm s b g i j

omit [DecidableEq ι] in
private theorem central_sum (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (p : ι → ℝ) :
    let a := ∑ i, p i / (s - b i)
    g s * (a * ∑ i, -p i / (s - b i) ^ 2) + deriv g s / 2 * a ^ 2 =
      ∑ i, ∑ j, p i * p j * centralTerm s b g i j := by
  dsimp only
  let u (i : ι) := p i / (b i - s)
  let v (i : ι) := p i / (b i - s) ^ 2
  have h₁ : (∑ i, p i / (s - b i)) = -(∑ i, u i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change p i / (s - b i) = -(p i / (b i - s))
    rw [← neg_sub (b i) s, div_neg]
  have h₂ : (∑ i, -p i / (s - b i) ^ 2) = -(∑ i, v i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change -p i / (s - b i) ^ 2 = -(p i / (b i - s) ^ 2)
    rw [← neg_sub (b i) s, neg_sq, neg_div]
  rw [h₁, h₂, neg_mul_neg, neg_sq, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [centralTerm, u, v, div_eq_mul_inv, _root_.mul_inv_rev, pow_two]
  ring

private theorem peripheral_row_sum (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (p : ι → ℝ) (i : ι) :
    g (b i) * (p i * ((∑ j ∈ Finset.univ.erase i, p j / (b i - b j)) -
        p i / (b i - s)) / (b i - s) ^ 2) +
        deriv g (b i) / 2 * (p i / (b i - s)) ^ 2 =
      ∑ j, p i * p j * peripheralTerm s b g i j := by
  have hsum (j : ι) (h : j ∈ Finset.univ.erase i) :
      p i * p j * peripheralTerm s b g i j =
        (p i * g (b i) / (b i - s) ^ 2) * (p j / (b i - b j)) := by
    have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase h)
    simp only [peripheralTerm, ite_eq_right hne, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun j hj => hsum j hj), ← Finset.mul_sum]
  simp only [peripheralTerm, ite_true, div_eq_mul_inv, _root_.mul_inv_rev, pow_succ, pow_zero,
    mul_inv_rev, one_mul]
  ring

private theorem arrowheadTraceSecond_eq_ordered_sum
    (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (p : ι → ℝ) :
    arrowheadTraceSecond s b g p =
      ∑ i, ∑ j, p i * p j * orderedCoefficient s b g i j := by
  dsimp only [arrowheadTraceSecond]
  rw [central_sum s b g p]
  simp_rw [peripheral_row_sum]
  simp only [orderedCoefficient, mul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
private theorem add_orderedCoefficient_eq_dslope (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ)
    (hb : Function.Injective b) (hbs : ∀ i, b i ≠ s)
    (hg : ∀ i, DifferentiableAt ℝ g (b i)) (i j : ι) :
    orderedCoefficient s b g i j + orderedCoefficient s b g j i =
      dslope (centeredTaylorRemainder g s) (b i) (b j) := by
  by_cases he : i = j
  · subst j
    rw [dslope_same, deriv_centeredTaylorRemainder g s (b i) (hbs i) (hg i)]
    simp only [orderedCoefficient, centralTerm, peripheralTerm, ite_true]
    field_simp [sub_ne_zero.mpr (hbs i)]
    ring
  · have hbi : b i ≠ b j := fun hh => he (hb hh)
    have hbj := hbi.symm
    rw [dslope_of_ne _ hbj, slope_def_field]
    simp only [orderedCoefficient, centralTerm, peripheralTerm, ite_eq_right he,
      ite_eq_right (Ne.symm he),
      centeredTaylorRemainder]
    field_simp [sub_ne_zero.mpr (hbs i), sub_ne_zero.mpr (hbs j),
      sub_ne_zero.mpr hbi, sub_ne_zero.mpr hbj]
    ring

/-- The second-order coefficient is half of the quadratic form of the third
divided differences of the first derivative. -/
theorem two_mul_arrowheadTraceSecond
    (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (p : ι → ℝ)
    (hb : Function.Injective b) (hbs : ∀ i, b i ≠ s)
    (hg : ∀ i, DifferentiableAt ℝ g (b i)) :
    2 * arrowheadTraceSecond s b g p =
      ∑ i, ∑ j, p i * p j * dslope (centeredTaylorRemainder g s) (b i) (b j) := by
  rw [arrowheadTraceSecond_eq_ordered_sum, two_mul]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_orderedCoefficient_eq_dslope s b g hb hbs hg i j]
  ring

/-- Subtracting the doubled positive and negative weights leaves the negative
quadratic form on the signed weights. -/
theorem arrowheadTraceSecond_polarization
    (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (u v : ι → ℝ)
    (hb : Function.Injective b) (hbs : ∀ i, b i ≠ s)
    (hg : ∀ i, DifferentiableAt ℝ g (b i)) :
    2 * arrowheadTraceSecond s b g (fun i => u i + v i) -
        arrowheadTraceSecond s b g (fun i => 2 * u i) -
        arrowheadTraceSecond s b g (fun i => 2 * v i) =
      -(∑ i, ∑ j, (u i - v i) * (u j - v j) *
        dslope (centeredTaylorRemainder g s) (b i) (b j)) := by
  rw [← two_mul_arrowheadTraceSecond s b g (fun i => u i - v i) hb hbs hg]
  simp_rw [arrowheadTraceSecond_eq_ordered_sum]
  let K := orderedCoefficient s b g
  let W (p : ι → ℝ) (i j : ι) := p i * p j * K i j
  have hzero : (∑ i, ∑ j,
      (2 * W (fun l => u l + v l) i j -
        W (fun l => 2 * u l) i j - W (fun l => 2 * v l) i j +
        2 * W (fun l => u l - v l) i j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    dsimp only [W]
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hzero
  dsimp only [W, K] at hzero
  linarith only [hzero]

theorem arrowheadTraceSecond_signed
    (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (w : ι → ℝ)
    (hb : Function.Injective b) (hbs : ∀ i, b i ≠ s)
    (hg : ∀ i, DifferentiableAt ℝ g (b i)) :
    2 * arrowheadTraceSecond s b g (fun i => |w i|) -
        arrowheadTraceSecond s b g (fun i => 2 * max (w i) 0) -
        arrowheadTraceSecond s b g (fun i => 2 * max (-w i) 0) =
      -(∑ i, ∑ j, w i * w j * dslope (centeredTaylorRemainder g s) (b i) (b j)) := by
  have hp (i : ι) : max (w i) 0 + max (-w i) 0 = |w i| := by
    rcases le_total 0 (w i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
  have hm (i : ι) : max (w i) 0 - max (-w i) 0 = w i := by
    rcases le_total 0 (w i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  simpa only [hp, hm] using arrowheadTraceSecond_polarization s b g
    (fun i => max (w i) 0) (fun i => max (-w i) 0) hb hbs hg

end FermionicRenyiAboveOne
