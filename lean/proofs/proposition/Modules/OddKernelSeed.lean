import KernelTaylorExpansion

open Matrix Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace FerRenyiKernel

/-- The real signs left after rotating the even and odd coefficient blocks. -/
def paritySign (n : ℕ) : ℝ := (-1) ^ (n / 2)

theorem coefficientsPositive_paritySign (C : ℕ → ℕ → ℝ)
    (hC : CoefficientsPositive C) :
    CoefficientsPositive (fun p q => paritySign p * C p q * paritySign q) := by
  intro n
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun p q => C p.val q.val
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun p => paritySign p.val)
  have h : (D * A * Dᴴ).PosSemidef := (hC n).mul_mul_conjTranspose_same D
  rwa [show Dᴴ = D by simp [D], show D * A * D =
    Matrix.of (fun p q => paritySign p.val * C p.val q.val * paritySign q.val) by
      ext p q
      simp [D, A, Matrix.diagonal_mul, Matrix.mul_diagonal]] at h

/-- If the Taylor coefficients of two analytic kernels differ by the parity-sign
congruence, local positivity transfers from the first germ to the second. -/
theorem positive_neighborhood_of_parity_coefficients
    (K L : ℝ → ℝ → ℝ) (P Q : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (0, 0))
    (hQ : HasFPowerSeriesAt (fun z : ℝ × ℝ => L z.1 z.2) Q (0, 0))
    (hcoeff : bivariateCoefficient Q =
      fun p q => paritySign p * bivariateCoefficient P p q * paritySign q)
    (S : Set ℝ) (hS : S ∈ 𝓝 0) (hK : PositiveOn K S) :
    ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧ PositiveOn L U := by
  refine positive_neighborhood_of_hasFPowerSeriesAt L 0 Q hQ ?_
  rw [hcoeff]
  exact coefficientsPositive_paritySign _ (coefficientsPositive_of_hasFPowerSeriesAt K 0 S hS hK P hP)

private noncomputable def splitMonomial (n p : ℕ) : (ℝ × ℝ) [×n]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
    (fun i => if i.val < p then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem splitMonomial_apply (n p : ℕ) (w : Fin n → ℝ × ℝ) :
    splitMonomial n p w = ∏ i : Fin n, if i.val < p then (w i).1 else (w i).2 := by
  rw [splitMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rw [List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  split <;> rfl

private theorem splitMonomial_norm_le (n p : ℕ) : ‖splitMonomial n p‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one (fun w => ?_)
  rw [splitMonomial_apply, one_mul, norm_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    rw [Prod.norm_def]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- A formal two-variable series whose homogeneous term has one monomial for
each bidegree of that total degree. -/
noncomputable def coefficientTableSeries (C : ℕ → ℕ → ℝ) :
    FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ :=
  fun n => ∑ k : Fin (n + 1), C k.val (n - k.val) • splitMonomial n k.val

private def initialPositions (n p : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < p

private theorem initialPositions_card (n p : ℕ) (hp : p ≤ n) :
    (initialPositions n p).card = p := by
  classical
  rw [initialPositions]
  let e : Fin p ↪ Fin n := Fin.castLEEmb hp
  have h : Finset.univ.filter (fun i : Fin n => i.val < p) =
      Finset.univ.map e := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      simp [e, j.isLt]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem splitMonomial_basis (n k : ℕ) (s : Finset (Fin n)) :
    splitMonomial n k (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))) =
      if s = initialPositions n k then 1 else 0 := by
  classical
  rw [splitMonomial_apply]
  by_cases h : s = initialPositions n k
  · subst s
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i.val < k <;> simp [Finset.piecewise, initialPositions, hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ initialPositions n k) := by
      by_contra! he
      exact h (Finset.ext he)
    have hi' : ¬(i ∈ s ↔ i.val < k) := by simpa [initialPositions] using hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hm : i ∈ s <;> by_cases hn : i.val < k <;> simp_all

/-- The constructed formal series has exactly the prescribed coefficients. -/
theorem bivariateCoefficient_coefficientTableSeries (C : ℕ → ℕ → ℝ) :
    bivariateCoefficient (coefficientTableSeries C) = C := by
  funext p q
  unfold bivariateCoefficient coefficientTableSeries
  simp only [_root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, splitMonomial_basis]
  calc
    _ = ∑ s : Finset (Fin (p + q)), ∑ k : Fin (p + q + 1),
        if s.card = p ∧ s = initialPositions (p + q) k.val then C k.val (p + q - k.val) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = p
      · simp only [h, true_and, ite_true]
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp_all
      · simp [h]
    _ = ∑ k : Fin (p + q + 1), ∑ s : Finset (Fin (p + q)),
        if s.card = p ∧ s = initialPositions (p + q) k.val then C k.val (p + q - k.val) else 0 :=
      Finset.sum_comm
    _ = _ := by
      have hk (k : Fin (p + q + 1)) : k.val ≤ p + q := by omega
      have hf (k : Fin (p + q + 1)) :
          (∑ s : Finset (Fin (p + q)),
            if s.card = p ∧ s = initialPositions (p + q) k.val then C k.val (p + q - k.val) else 0) =
            if k.val = p then C k.val (p + q - k.val) else 0 := by
        rw [Finset.sum_eq_single (initialPositions (p + q) k.val)]
        · simp [initialPositions_card _ _ (hk k)]
        · intro s _ h
          simp [h]
        · simp
      simp_rw [hf]
      rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (p + q + 1))]
      · simp
      · intro k _ h
        have h' : k.val ≠ p := fun he => h (Fin.ext he)
        simp [h']
      · simp


private theorem splitMonomial_const (n p : ℕ) (hp : p ≤ n) (x y : ℝ) :
    splitMonomial n p (fun _ => (x, y)) = x ^ p * y ^ (n - p) := by
  rw [splitMonomial_apply]
  have h : (fun i : Fin n => if i.val < p then x else y) =
      (initialPositions n p).piecewise (fun _ => x) (fun _ => y) := by
    funext i
    simp [initialPositions, Finset.piecewise]
  rw [h, Finset.prod_piecewise]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ (initialPositions n p)),
    initialPositions_card n p hp]

theorem coefficientTableSeries_apply (C : ℕ → ℕ → ℝ) (n : ℕ) (x y : ℝ) :
    coefficientTableSeries C n (fun _ => (x, y)) =
      ∑ k ∈ Finset.range (n + 1), C k (n - k) * (x ^ k * y ^ (n - k)) := by
  unfold coefficientTableSeries
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    splitMonomial_const n _ (Nat.le_of_lt_succ (Fin.isLt _))]
  exact Fin.sum_univ_eq_sum_range (fun k => C k (n - k) * (x ^ k * y ^ (n - k))) _

private theorem norm_coefficientTableSeries_le (C : ℕ → ℕ → ℝ)
    (a : ℕ → ℝ) (hC : ∀ p q, ‖C p q‖ ≤ a (p + q)) (n : ℕ) :
    ‖coefficientTableSeries C n‖ ≤ (n + 1 : ℝ) * a n := by
  unfold coefficientTableSeries
  calc
    _ ≤ ∑ k : Fin (n + 1), ‖C k.val (n - k.val) • splitMonomial n k.val‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (n + 1), a n := by
      apply Finset.sum_le_sum
      intro k _
      simp only [norm_smul]
      calc
        _ ≤ ‖C k.val (n - k.val)‖ * 1 := by
          gcongr
          exact splitMonomial_norm_le _ _
        _ ≤ a n := by
          simpa [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] using hC k.val (n - k.val)
    _ = _ := by simp [nsmul_eq_mul]

private theorem succ_le_pow_two (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem half_le_coefficientTableSeries_radius (C : ℕ → ℕ → ℝ)
    (a : ℕ → ℝ) (hC : ∀ p q, ‖C p q‖ ≤ a (p + q)) (r : ℝ≥0)
    (ha : Summable fun n : ℕ => a n * (r : ℝ) ^ n) :
    (↑(r / 2) : ℝ≥0∞) ≤ (coefficientTableSeries C).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ha
  intro n
  have ha₀ : 0 ≤ a n := by
    simpa using (norm_nonneg (C n 0)).trans (hC n 0)
  calc
    _ ≤ ((n + 1 : ℝ) * a n) * ((r : ℝ) / 2) ^ n := by
      rw [NNReal.coe_div, NNReal.coe_ofNat]
      exact mul_le_mul_of_nonneg_right (norm_coefficientTableSeries_le C a hC n) (by positivity)
    _ ≤ ((2 : ℝ) ^ n * a n) * ((r : ℝ) / 2) ^ n := by
      have hpow : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast succ_le_pow_two n
      gcongr
    _ = _ := by
      rw [mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow]
      congr 1
      ring


private theorem series_eq_ofScalars (P : FormalMultilinearSeries ℂ ℂ ℂ) :
    P = FormalMultilinearSeries.ofScalars ℂ P.coeff := by
  ext n
  simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.ofScalars,
    smul_eq_mul, mul_comm]

private theorem even_coeff_eq_zero_of_eventually_odd
    (h : ℂ → ℂ) (a : ℕ → ℂ)
    (hs : HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hodd : (fun z => h (-z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => -h z)) :
    ∀ n : ℕ, Even n → a n = 0 := by
  have hh : HasFPowerSeriesAt (fun z => h (-z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (-1)^n * a n)) 0 := by
    have hz : (-ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) 0 = 0 := by simp
    have hneg := (show HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ a)
      ((-ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) 0) by simpa only [hz] using hs)
      |>.compContinuousLinearMap (u := -ContinuousLinearMap.id ℂ ℂ)
    rwa [FormalMultilinearSeries.ofScalars_comp_neg_id] at hneg
  have hc := (hh.congr hodd).eq_formalMultilinearSeries hs.neg
  intro n hn
  have he := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hc
  simp [FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars, hn.neg_one_pow,
    List.prod_ofFn] at he
  linear_combination he / 2

private theorem paritySign_norm (n : ℕ) : ‖paritySign n‖ = 1 := by
  simp [paritySign, norm_pow]

private theorem shifted_summable (a : ℕ → ℂ) {r : ℝ≥0} (hr0 : 0 < (r : ℝ))
    (hr : (r : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    Summable fun n : ℕ => ‖a (n + 1)‖ * (r : ℝ) ^ n := by
  have h := (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hr
  simp only [FormalMultilinearSeries.ofScalars, norm_smul,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one] at h
  have h' := (summable_nat_add_iff 1).mpr h
  convert h'.mul_left ((r : ℝ)⁻¹) using 1
  funext n
  rw [pow_succ]
  field_simp

private theorem parity_I_power (p q : ℕ) (h : Even (p + q)) :
    Complex.I ^ p * (-Complex.I) ^ q =
      (paritySign p : ℂ) * (paritySign q : ℂ) := by
  have hpow (z : ℂ) (hz : z ^ 2 = -1) (n : ℕ) :
      z ^ n = (paritySign n : ℂ) * z ^ (n % 2) := by
    conv_lhs => rw [show n = 2 * (n / 2) + n % 2 by omega]
    rw [pow_add, pow_mul, hz]
    simp [paritySign]
  have hq : (-Complex.I) ^ 2 = -1 := by simp
  rw [hpow Complex.I Complex.I_sq p, hpow (-Complex.I) hq q]
  have hm : p % 2 = q % 2 := by obtain ⟨k, hk⟩ := h; omega
  rw [hm]
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · simp [hq]
  · simp only [hq, pow_one]
    calc
      _ = (paritySign p : ℂ) * (paritySign q : ℂ) * -(Complex.I ^ 2) := by ring
      _ = _ := by simp

private theorem parity_rotated_term
    (a : ℕ → ℂ) (ha : ∀ n : ℕ, Even n → a n = 0) (p q : ℕ) (x y : ℝ) :
    (a (p + q + 1) * (((x : ℂ) * Complex.I) ^ p *
      ((y : ℂ) * (-Complex.I)) ^ q)).re =
      (paritySign p * (a (p + q + 1)).re * paritySign q) * (x ^ p * y ^ q) := by
  by_cases h : Even (p + q)
  · rw [mul_pow, mul_pow]
    have h₁ : a (p + q + 1) * (((x : ℂ) ^ p * Complex.I ^ p) *
        ((y : ℂ) ^ q * (-Complex.I) ^ q)) =
        (a (p + q + 1) * ((x : ℂ) ^ p * (y : ℂ) ^ q)) *
          (Complex.I ^ p * (-Complex.I) ^ q) := by ring
    rw [h₁, parity_I_power p q h, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  · have hn : Even (p + q + 1) := by
      rcases (p + q).even_or_odd with he | ⟨k, hk⟩
      · exact (h he).elim
      · exact ⟨k + 1, by omega⟩
    rw [ha _ hn]
    simp


private theorem scalar_tail_difference_hasSum
    {h : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ≥0∞}
    (hP : HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    {x y : ℂ} (hx : x ∈ Metric.eball 0 r) (hy : y ∈ Metric.eball 0 r) :
    HasSum (fun n : ℕ => a (n + 1) * (x ^ (n + 1) - y ^ (n + 1))) (h x - h y) := by
  have hx' : HasSum (fun n : ℕ => a n * x ^ n) (h x) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hP.hasSum hx
  have hy' : HasSum (fun n : ℕ => a n * y ^ n) (h y) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hP.hasSum hy
  have hsum : HasSum (fun n : ℕ => a n * (x ^ n - y ^ n)) (h x - h y) := by
    simpa only [mul_sub] using hx'.sub hy'
  apply (hasSum_nat_add_iff (f := fun n => a n * (x ^ n - y ^ n)) 1).mpr
  simpa using hsum

private theorem geom_coeff_diff (a x y : ℂ) (n : ℕ) :
    a * (x ^ (n + 1) - y ^ (n + 1)) =
      (x - y) * (∑ k ∈ Finset.range (n + 1), a * (x ^ k * y ^ (n - k))) := by
  have h := geom_sum₂_mul x y (n + 1)
  rw [Nat.add_sub_cancel] at h
  rw [← h, ← Finset.mul_sum]
  ring

private def realHankel (a : ℕ → ℂ) (p q : ℕ) : ℝ := (a (p + q + 1)).re

private def imaginaryHankel (a : ℕ → ℂ) (p q : ℕ) : ℝ :=
  paritySign p * realHankel a p q * paritySign q

private theorem real_axis_sum_mul
    {h : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ≥0∞}
    (hP : HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    {x y : ℝ} (hx : (x : ℂ) ∈ Metric.eball 0 r) (hy : (y : ℂ) ∈ Metric.eball 0 r)
    (hxy : (x, y) ∈ Metric.eball (0 : ℝ × ℝ) (coefficientTableSeries (realHankel a)).radius) :
    (x - y) * (coefficientTableSeries (realHankel a)).sum (x, y) =
      (h (x : ℂ)).re - (h (y : ℂ)).re := by
  have hsum := Complex.reCLM.hasSum (scalar_tail_difference_hasSum hP hx hy)
  have htable := ((coefficientTableSeries (realHankel a)).hasSum hxy).mul_left (x - y)
  apply htable.unique
  convert hsum using 1
  · funext n
    change _ = (a (n + 1) * (((x : ℂ) ^ (n + 1)) - ((y : ℂ) ^ (n + 1)))).re
    rw [coefficientTableSeries_apply, geom_coeff_diff]
    simp only [Complex.re_sum, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have htot : k + (n - k) = n := Nat.add_sub_of_le hk'
    simp only [realHankel, htot, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · simp

private theorem imaginary_axis_sum_mul
    {h : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ≥0∞}
    (hP : HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    (ha : ∀ n, Even n → a n = 0)
    {x y : ℝ} (hx : (x : ℂ) * Complex.I ∈ Metric.eball 0 r)
    (hy : (y : ℂ) * (-Complex.I) ∈ Metric.eball 0 r)
    (hxy : (x, y) ∈ Metric.eball (0 : ℝ × ℝ) (coefficientTableSeries (imaginaryHankel a)).radius) :
    (x + y) * (coefficientTableSeries (imaginaryHankel a)).sum (x, y) =
      (h ((x : ℂ) * Complex.I)).im - (h ((y : ℂ) * (-Complex.I))).im := by
  have hsum := Complex.imCLM.hasSum (scalar_tail_difference_hasSum hP hx hy)
  have htable := ((coefficientTableSeries (imaginaryHankel a)).hasSum hxy).mul_left (x + y)
  apply htable.unique
  convert hsum using 1
  · funext n
    change _ = (a (n + 1) * ((((x : ℂ) * Complex.I) ^ (n + 1)) -
      (((y : ℂ) * (-Complex.I)) ^ (n + 1)))).im
    rw [coefficientTableSeries_apply, geom_coeff_diff]
    have hab : (x : ℂ) * Complex.I - (y : ℂ) * (-Complex.I) =
        ((x + y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hab]
    simp only [mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have htot : k + (n - k) = n := Nat.add_sub_of_le hk'
    simpa only [imaginaryHankel, realHankel, htot] using
      (parity_rotated_term a ha k (n - k) x y).symm
  · simp


private theorem real_axis_table_eq
    {h : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ≥0∞}
    (hP : HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    (δ : ℝ≥0) (hδ : (δ : ℝ≥0∞) ≤ r)
    (hδ' : (δ : ℝ≥0∞) ≤ (coefficientTableSeries (realHankel a)).radius)
    {x y : ℝ} (hx : ‖x‖₊ < δ) (hy : ‖y‖₊ < δ) :
    (coefficientTableSeries (realHankel a)).sum (x, y) =
      dslope (fun z : ℝ => (h (z : ℂ)).re) x y := by
  let P := coefficientTableSeries (realHankel a)
  have hpair (z : ℝ) (hz : ‖z‖₊ < δ) :
      (z, x) ∈ Metric.eball (0 : ℝ × ℝ) P.radius := by
    apply mem_eball_zero_iff.mpr
    change (↑‖(z, x)‖₊ : ℝ≥0∞) < P.radius
    rw [Prod.nnnorm_def]
    exact (ENNReal.coe_lt_coe.mpr (max_lt hz hx)).trans_le hδ'
  have hoff (v w : ℝ) (hv : ‖v‖₊ < δ) (hw : ‖w‖₊ < δ) (hne : w ≠ v) :
      P.sum (v, w) = slope (fun z : ℝ => (h (z : ℂ)).re) v w := by
    have hcast (z : ℝ) (hz : ‖z‖₊ < δ) : (z : ℂ) ∈ Metric.eball 0 r := by
      apply mem_eball_zero_iff.mpr
      change (↑‖(z : ℂ)‖₊ : ℝ≥0∞) < r
      rw [Complex.nnnorm_real]
      exact (ENNReal.coe_lt_coe.mpr hz).trans_le hδ
    have hp : (v, w) ∈ Metric.eball (0 : ℝ × ℝ) P.radius := by
      apply mem_eball_zero_iff.mpr
      change (↑‖(v, w)‖₊ : ℝ≥0∞) < P.radius
      rw [Prod.nnnorm_def]
      exact (ENNReal.coe_lt_coe.mpr (max_lt hv hw)).trans_le hδ'
    have he := real_axis_sum_mul hP (hcast v hv) (hcast w hw) hp
    rw [slope_def_field, eq_div_iff (sub_ne_zero.mpr hne)]
    change (v - w) * P.sum (v, w) = _ at he
    linarith
  by_cases he : y = x
  · subst y
    have hball : (x, x) ∈ Metric.eball (0 : ℝ × ℝ) P.radius := hpair x hx
    have hcont : ContinuousAt (fun z : ℝ => P.sum (x, z)) x := by
      have hc := P.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds hball)
      exact hc.comp (continuous_const.prodMk continuous_id).continuousAt
    have hlim : Tendsto (slope (fun z : ℝ => (h (z : ℂ)).re) x) (𝓝[≠] x)
        (𝓝 (P.sum (x, x))) := by
      apply (hcont.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x)).congr'
      have hsmall' : ∀ᶠ z in 𝓝 x, ‖z‖₊ < δ :=
        (isOpen_lt continuous_nnnorm continuous_const).mem_nhds hx
      have hsmall : ∀ᶠ z in 𝓝[≠] x, ‖z‖₊ < δ :=
        nhdsWithin_le_nhds hsmall'
      filter_upwards [self_mem_nhdsWithin, hsmall] with z hz hn
      exact hoff x z hx hn hz
    rw [dslope_same, (hasDerivAt_iff_tendsto_slope.mpr hlim).deriv]
  · rw [dslope_of_ne _ he]
    exact hoff x y hx hy he

/-- Positivity of the real divided-difference kernel of an odd complex analytic germ
gives a positive kernel on a small interval of the positive imaginary axis. -/
theorem positive_imaginary_seed_of_odd_germ
    (h : ℂ → ℂ) (hP : AnalyticAt ℂ h 0)
    (hodd : (fun z => h (-z)) =ᶠ[𝓝 (0 : ℂ)] (fun z => -h z))
    (S : Set ℝ) (hS : S ∈ 𝓝 0)
    (hR : PositiveOn (dslope (fun x : ℝ => (h (x : ℂ)).re)) S) :
    ∃ ε : ℝ, 0 < ε ∧ PositiveOn (fun x y : ℝ =>
      ((h ((x : ℂ) * Complex.I)).im + (h ((y : ℂ) * Complex.I)).im) / (x + y))
        (Ioo 0 ε) := by
  obtain ⟨P, hP⟩ := hP
  let a := P.coeff
  rw [series_eq_ofScalars P] at hP
  change HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ a) 0 at hP
  have ha := even_coeff_eq_zero_of_eventually_odd h a hP hodd
  obtain ⟨R, hP⟩ := hP
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hsum := shifted_summable a hrpos (hr.trans_le hP.r_le)
  let δ : ℝ≥0 := r / 2
  have hδpos : 0 < δ := div_pos (ENNReal.coe_pos.mp hr0) (by norm_num)
  have hδr : (δ : ℝ≥0∞) ≤ R := by
    have hrle : δ ≤ r := by dsimp [δ]; exact div_le_self zero_le (by norm_num)
    exact (ENNReal.coe_le_coe.mpr hrle).trans hr.le
  let A := coefficientTableSeries (realHankel a)
  let B := coefficientTableSeries (imaginaryHankel a)
  have hreal (p q : ℕ) : ‖realHankel a p q‖ ≤ ‖a (p + q + 1)‖ :=
    Complex.abs_re_le_norm _
  have hδA : (δ : ℝ≥0∞) ≤ A.radius :=
    half_le_coefficientTableSeries_radius (realHankel a) (fun n => ‖a (n + 1)‖) hreal r hsum
  have hδB : (δ : ℝ≥0∞) ≤ B.radius := by
    apply half_le_coefficientTableSeries_radius (imaginaryHankel a) (fun n => ‖a (n + 1)‖) _ r hsum
    intro p q
    simpa only [imaginaryHankel, norm_mul, paritySign_norm, one_mul, mul_one] using hreal p q
  have hpA : HasFPowerSeriesAt (fun z : ℝ × ℝ => A.sum (z.1, z.2)) A (0, 0) := by
    change HasFPowerSeriesAt A.sum A (0 : ℝ × ℝ)
    exact (A.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hδpos).trans_le hδA)).hasFPowerSeriesAt
  have hpB : HasFPowerSeriesAt (fun z : ℝ × ℝ => B.sum (z.1, z.2)) B (0, 0) := by
    change HasFPowerSeriesAt B.sum B (0 : ℝ × ℝ)
    exact (B.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hδpos).trans_le hδB)).hasFPowerSeriesAt
  let T := S ∩ {x : ℝ | ‖x‖₊ < δ}
  have hT : T ∈ 𝓝 (0 : ℝ) :=
    inter_mem hS ((isOpen_lt continuous_nnnorm continuous_const).mem_nhds (by simpa using hδpos))
  have hTA : PositiveOn (fun x y => A.sum (x, y)) T := by
    intro n z hz
    convert hR n z (fun i => (hz i).1) using 1
    ext i j
    exact real_axis_table_eq hP δ hδr hδA (hz i).2 (hz j).2
  have hcoeff : bivariateCoefficient B =
      fun p q => paritySign p * bivariateCoefficient A p q * paritySign q := by
    simp only [A, B, bivariateCoefficient_coefficientTableSeries]
    rfl
  obtain ⟨U, hU, h0, hBU⟩ :=
    positive_neighborhood_of_parity_coefficients (fun x y => A.sum (x, y))
      (fun x y => B.sum (x, y)) A B hpA hpB hcoeff T hT hTA
  have hoddAxis : ∀ᶠ y : ℝ in 𝓝 0,
      h ((y : ℂ) * (-Complex.I)) = -h ((y : ℂ) * Complex.I) := by
    have hc : Continuous (fun y : ℝ => (y : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.mul continuous_const
    have ht : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    filter_upwards [ht.eventually hodd] with y hy
    rw [mul_neg]
    exact hy
  have hseed : ∀ᶠ y : ℝ in 𝓝 0, y ∈ U ∧ ‖y‖₊ < δ ∧
      h ((y : ℂ) * (-Complex.I)) = -h ((y : ℂ) * Complex.I) := by
    filter_upwards [hU.mem_nhds h0, (isOpen_lt continuous_nnnorm continuous_const).mem_nhds
      (show ‖(0 : ℝ)‖₊ < δ by simpa using hδpos), hoddAxis] with y hy hz ho
    exact ⟨hy, hz, ho⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hseed
  refine ⟨ε, hε, ?_⟩
  intro n z hz
  have hi (i : Fin n) : z i ∈ U ∧ ‖z i‖₊ < δ ∧
      h ((z i : ℂ) * (-Complex.I)) = -h ((z i : ℂ) * Complex.I) := by
    apply hεsub
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (hz i).1] using (hz i).2
  have hcast (x : ℝ) (hx : ‖x‖₊ < δ) :
      (x : ℂ) * Complex.I ∈ Metric.eball 0 R ∧
      (x : ℂ) * (-Complex.I) ∈ Metric.eball 0 R := by
    constructor <;> apply mem_eball_zero_iff.mpr <;>
      change (↑‖_‖₊ : ℝ≥0∞) < R <;>
      simpa [nnnorm_mul, Complex.nnnorm_I, Complex.nnnorm_real] using
        (ENNReal.coe_lt_coe.mpr hx).trans_le hδr
  have hpsd := hBU n z (fun i => (hi i).1)
  convert hpsd using 1
  ext i j
  have hpair : (z i, z j) ∈ Metric.eball (0 : ℝ × ℝ) B.radius := by
    apply mem_eball_zero_iff.mpr
    change (↑‖(z i, z j)‖₊ : ℝ≥0∞) < B.radius
    rw [Prod.nnnorm_def]
    exact (ENNReal.coe_lt_coe.mpr (max_lt (hi i).2.1 (hi j).2.1)).trans_le hδB
  have ht := imaginary_axis_sum_mul hP ha (hcast (z i) (hi i).2.1).1
    (hcast (z j) (hi j).2.1).2 hpair
  rw [(hi j).2.2, Complex.neg_im, sub_neg_eq_add] at ht
  simp only [Matrix.of_apply]
  rw [div_eq_iff (ne_of_gt (add_pos (hz i).1 (hz j).1))]
  exact ht.symm.trans (mul_comm _ _)


/-- The divided difference of the real part of a complex analytic germ has a
convergent real two-variable power series on a ball about the diagonal center. -/
theorem exists_realSlope_powerSeriesBall_of_germ (h : ℂ → ℂ) (hP : AnalyticAt ℂ h 0) :
    ∃ (A : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (δ : ℝ≥0), 0 < δ ∧
      HasFPowerSeriesOnBall (fun z : ℝ × ℝ => dslope (fun x : ℝ => (h (x : ℂ)).re) z.1 z.2)
        A (0, 0) δ := by
  obtain ⟨P, hP⟩ := hP
  let a := P.coeff
  rw [series_eq_ofScalars P] at hP
  change HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ a) 0 at hP
  obtain ⟨R, hP⟩ := hP
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr0
  let δ : ℝ≥0 := r / 2
  have hδpos : 0 < δ := div_pos (ENNReal.coe_pos.mp hr0) (by norm_num)
  have hδR : (δ : ℝ≥0∞) ≤ R := by
    have hrle : δ ≤ r := div_le_self zero_le (by norm_num)
    exact (ENNReal.coe_le_coe.mpr hrle).trans hr.le
  let A := coefficientTableSeries (realHankel a)
  have hδA : (δ : ℝ≥0∞) ≤ A.radius :=
    half_le_coefficientTableSeries_radius _ (fun n => ‖a (n + 1)‖)
      (fun p q => Complex.abs_re_le_norm _) r (shifted_summable a hrpos (hr.trans_le hP.r_le))
  refine ⟨A, δ, hδpos, ?_⟩
  have hA := (A.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hδpos).trans_le hδA)).mono
    (ENNReal.coe_pos.mpr hδpos) hδA
  apply hA.congr
  intro z hz
  have hz' : max ‖z.1‖₊ ‖z.2‖₊ < δ := by
    have h := mem_eball_zero_iff.mp hz
    change (↑‖z‖₊ : ℝ≥0∞) < ↑δ at h
    exact (ENNReal.coe_lt_coe.mp h : ‖z‖₊ < δ)
  exact real_axis_table_eq hP δ hδR hδA
    ((le_max_left _ _).trans_lt hz') ((le_max_right _ _).trans_lt hz')

end FerRenyiKernel
