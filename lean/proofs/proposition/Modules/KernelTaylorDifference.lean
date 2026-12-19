import AnalyticKernelPositivity

open Matrix Filter Asymptotics
open scoped BigOperators Topology

namespace FerRenyiKernel

/-- The homogeneous coefficient of a bivariate formal series at a given bidegree. -/
noncomputable def bivariateCoefficient (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (p q : ℕ) : ℝ :=
  ∑ s : Finset (Fin (p + q)),
    if s.card = p then
      P (p + q) (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1)))
    else 0

private theorem homogeneous_apply (d : ℕ)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin d => ℝ × ℝ) ℝ) (x y : ℝ) :
    P (fun _ => (x, y)) =
      ∑ s : Finset (Fin d), x ^ s.card * y ^ (d - s.card) *
        P (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))) := by
  have hxy : (fun _ : Fin d => (x, y)) =
      (fun _ => x • ((1, 0) : ℝ × ℝ)) + (fun _ => y • ((0, 1) : ℝ × ℝ)) := by
    funext i
    simp
  rw [hxy]
  change P.toMultilinearMap _ = _
  rw [MultilinearMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs :
      (s.piecewise (fun _ => x • ((1, 0) : ℝ × ℝ)) (fun _ => y • ((0, 1) : ℝ × ℝ))) =
        fun i => (s.piecewise (fun _ => x) (fun _ => y) i) •
          (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1)) i : ℝ × ℝ) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [hs, MultilinearMap.map_smul_univ]
  simp [Finset.prod_piecewise, Finset.card_sdiff_of_subset (Finset.subset_univ s), smul_eq_mul]

private theorem sum_differenceWeight_pow_fin {n : ℕ} (p : Fin n) (k : ℕ) :
    (∑ i : Fin n, differenceWeight p.val i.val * (i.val : ℝ) ^ k) =
      ∑ i ∈ Finset.range (p.val + 1), differenceWeight p.val i * (i : ℝ) ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => differenceWeight p.val i * (i : ℝ) ^ k)]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j _ hj
  have hj' : p.val < j := by simpa using hj
  simp [differenceWeight, Nat.choose_eq_zero_of_lt hj']

noncomputable def weightedSamples {n : ℕ} (p q : Fin n) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, differenceWeight p.val i.val * differenceWeight q.val j.val *
    f i.val j.val

private theorem weightedSamples_homogeneous {n : ℕ} (p q : Fin n) (d : ℕ)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin d => ℝ × ℝ) ℝ) :
    weightedSamples p q (fun x y => P (fun _ => (x, y))) =
      ∑ s : Finset (Fin d),
        (∑ i : Fin n, differenceWeight p.val i.val * (i.val : ℝ) ^ s.card) *
        (∑ j : Fin n, differenceWeight q.val j.val * (j.val : ℝ) ^ (d - s.card)) *
        P (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))) := by
  unfold weightedSamples
  simp only [homogeneous_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Finset (Fin d))))]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Mixed forward differences kill every homogeneous layer below their total order. -/
theorem weightedSamples_homogeneous_zero {n : ℕ} (p q : Fin n) {d : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin d => ℝ × ℝ) ℝ)
    (hd : d < p.val + q.val) :
    weightedSamples p q (fun x y => P (fun _ => (x, y))) = 0 := by
  rw [weightedSamples_homogeneous]
  apply Finset.sum_eq_zero
  intro s _
  have hs : s.card ≤ d := by simpa using Finset.card_le_univ s
  by_cases h : s.card < p.val
  · rw [sum_differenceWeight_pow_fin, differenceWeight_sum_pow_zero h, zero_mul, zero_mul]
  · have h' : d - s.card < q.val := by omega
    rw [sum_differenceWeight_pow_fin q, differenceWeight_sum_pow_zero h', mul_zero, zero_mul]

/-- The first surviving homogeneous layer gives the bivariate Taylor coefficient. -/
theorem weightedSamples_homogeneous_order {n : ℕ} (p q : Fin n)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) :
    weightedSamples p q (fun x y => P (p.val + q.val) (fun _ => (x, y))) =
      ((p.val.factorial : ℝ) * (q.val.factorial : ℝ)) *
        bivariateCoefficient P p.val q.val := by
  rw [weightedSamples_homogeneous]
  unfold bivariateCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.card ≤ p.val + q.val := by simpa using Finset.card_le_univ s
  by_cases h : s.card = p.val
  · simp [h, sum_differenceWeight_pow_fin, differenceWeight_sum_pow_factorial]
  · simp only [ite_eq_right h, mul_zero]
    by_cases hlt : s.card < p.val
    · rw [sum_differenceWeight_pow_fin, differenceWeight_sum_pow_zero hlt, zero_mul, zero_mul]
    · have hq : p.val + q.val - s.card < q.val := by omega
      rw [sum_differenceWeight_pow_fin q, differenceWeight_sum_pow_zero hq, mul_zero, zero_mul]


private theorem weightedSamples_sub {n : ℕ} (p q : Fin n) (f g : ℝ → ℝ → ℝ) :
    weightedSamples p q (fun x y => f x y - g x y) =
      weightedSamples p q f - weightedSamples p q g := by
  simp only [weightedSamples, mul_sub, Finset.sum_sub_distrib]

private theorem weightedSamples_partialSum {n : ℕ} (p q : Fin n)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (t : ℝ) :
    weightedSamples p q (fun x y => P.partialSum (p.val + q.val + 1) (t • (x, y))) =
      t ^ (p.val + q.val) * (((p.val.factorial : ℝ) * (q.val.factorial : ℝ)) *
        bivariateCoefficient P p.val q.val) := by
  have hsmul (k : ℕ) (x y : ℝ) :
      P k (fun _ => t • (x, y)) = t ^ k * P k (fun _ => (x, y)) := by
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [smul_eq_mul]
  have hsum :
      weightedSamples p q (fun x y => P.partialSum (p.val + q.val + 1) (t • (x, y))) =
        ∑ k ∈ Finset.range (p.val + q.val + 1),
          t ^ k * weightedSamples p q (fun x y => P k (fun _ => (x, y))) := by
    simp only [weightedSamples, FormalMultilinearSeries.partialSum, hsmul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.range (p.val + q.val + 1))]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, weightedSamples_homogeneous_order]
  intro k hk
  rw [weightedSamples_homogeneous_zero _ _ _ (Finset.mem_range.mp hk), mul_zero]

private theorem oneDirection_error (K : ℝ → ℝ → ℝ) (c : ℝ)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c))
    (x y : ℝ) (m : ℕ) :
    (fun t : ℝ => K (c + x * t) (c + y * t) - P.partialSum m (t • (x, y)))
      =O[𝓝 0] (fun t : ℝ => t ^ m) := by
  have ht : Tendsto (fun t : ℝ => t • (x, y)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
    have hc : Continuous (fun t : ℝ => t • (x, y)) := by fun_prop
    simpa using hc.tendsto 0
  have hcomp := (hP.isBigO_sub_partialSum_pow m).comp_tendsto ht
  rcases isBigO_iff.mp hcomp with ⟨C, hC⟩
  refine isBigO_iff.mpr ⟨C * ‖(x, y)‖ ^ m, ?_⟩
  filter_upwards [hC] with t ht
  change ‖K (c + t * x) (c + t * y) - P.partialSum m (t • (x, y))‖ ≤
    C * ‖‖t • (x, y)‖ ^ m‖ at ht
  rw [norm_smul, mul_pow] at ht
  have hnonneg : 0 ≤ ‖t‖ ^ m * ‖(x, y)‖ ^ m := by positivity
  rw [Real.norm_of_nonneg hnonneg] at ht
  rw [mul_comm x t, mul_comm y t, norm_pow]
  calc
    _ ≤ C * (‖t‖ ^ m * ‖(x, y)‖ ^ m) := ht
    _ = _ := by ring

private theorem weightedSamples_error {n : ℕ} (p q : Fin n) (K : ℝ → ℝ → ℝ) (c : ℝ)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c))
    (m : ℕ) :
    (fun t : ℝ =>
      weightedSamples p q (fun x y =>
        K (c + x * t) (c + y * t) - P.partialSum m (t • (x, y))))
      =O[𝓝 0] (fun t : ℝ => t ^ m) := by
  unfold weightedSamples
  rw [show (fun t : ℝ =>
      ∑ i : Fin n, ∑ j : Fin n, differenceWeight p.val i.val * differenceWeight q.val j.val *
        (K (c + (i.val : ℝ) * t) (c + (j.val : ℝ) * t) -
          P.partialSum m (t • ((i.val : ℝ), (j.val : ℝ))))) =
      ∑ i : Fin n, ∑ j : Fin n, (fun t : ℝ =>
        differenceWeight p.val i.val * differenceWeight q.val j.val *
        (K (c + (i.val : ℝ) * t) (c + (j.val : ℝ) * t) -
          P.partialSum m (t • ((i.val : ℝ), (j.val : ℝ))))) by
    funext t
    simp only [Finset.sum_apply]]
  exact IsBigO.sum (fun i _ => IsBigO.sum (fun j _ =>
    (oneDirection_error K c P hP i.val j.val m).const_mul_left _))

private theorem differenceMatrix_apply {n : ℕ} (p q : Fin n)
    (K : ℝ → ℝ → ℝ) (c t : ℝ) :
    (differenceMatrix t n * samplingMatrix K c t n * (differenceMatrix t n)ᵀ) p q =
      weightedSamples p q (fun x y => K (c + x * t) (c + y * t)) /
        (((p.val.factorial : ℝ) * (q.val.factorial : ℝ)) * t ^ (p.val + q.val)) := by
  simp only [differenceMatrix, samplingMatrix, weightedSamples, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, pow_add]
  ring

/-- The conjugated finite sampling matrices converge entrywise to the Taylor coefficients. -/
theorem difference_limit_of_hasFPowerSeriesAt (K : ℝ → ℝ → ℝ) (c : ℝ)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c))
    (n : ℕ) (p q : Fin n) :
    Tendsto (fun t => (differenceMatrix t n * samplingMatrix K c t n *
      (differenceMatrix t n)ᵀ) p q) (𝓝[≠] 0) (𝓝 (bivariateCoefficient P p.val q.val)) := by
  let k := p.val + q.val
  let a : ℝ := (p.val.factorial : ℝ) * (q.val.factorial : ℝ)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let err : ℝ → ℝ := fun t =>
    weightedSamples p q (fun x y => K (c + x * t) (c + y * t) - P.partialSum (k + 1) (t • (x, y)))
  have hE : err =O[𝓝 0] (fun t : ℝ => t ^ (k + 1)) := weightedSamples_error p q K c P hP (k + 1)
  have hE' : err =o[𝓝 0] (fun t : ℝ => a * t ^ k) := by
    have h := hE.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self k))
    rwa [isLittleO_const_mul_right_iff ha]
  have hE0 := (hE'.mono (nhdsWithin_le_nhds : (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0)).tendsto_div_nhds_zero
  have hlim : Tendsto (fun t => bivariateCoefficient P p.val q.val + err t / (a * t ^ k))
      (𝓝[≠] 0) (𝓝 (bivariateCoefficient P p.val q.val)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hE0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have herr := weightedSamples_sub p q
    (fun x y => K (c + x * t) (c + y * t))
    (fun x y => P.partialSum (k + 1) (t • (x, y)))
  change err t = _ at herr
  rw [weightedSamples_partialSum p q P t] at herr
  rw [differenceMatrix_apply, herr]
  change _ + (_ - t ^ k * (a * _)) / (a * t ^ k) = _ / (a * t ^ k)
  field_simp [ha, ht']
  ring_nf

/-- A locally positive kernel has positive bivariate Taylor coefficient matrices. -/
theorem coefficientsPositive_of_hasFPowerSeriesAt (K : ℝ → ℝ → ℝ)
    (c : ℝ) (S : Set ℝ) (hS : S ∈ 𝓝 c) (hK : PositiveOn K S)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c)) :
    CoefficientsPositive (bivariateCoefficient P) :=
  coefficientsPositive_of_difference_limits K c S hS hK (bivariateCoefficient P)
    (difference_limit_of_hasFPowerSeriesAt K c P hP)

end FerRenyiKernel
