import KernelTaylorDifference

open Matrix Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace FerRenyiKernel

private theorem bivariateCoefficient_eq_sum
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) {p q d : ℕ} (hd : d = p + q) :
    (∑ s : {s : Finset (Fin d) // s.card = p},
      P d (s.val.piecewise (fun _ => (1, 0)) (fun _ => (0, 1)))) =
      bivariateCoefficient P p q := by
  subst d
  rw [bivariateCoefficient, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun s : Finset (Fin (p + q)) => s.card = p)
    (by simp) (fun s => P (p + q) (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))))).symm

private theorem piecewise_axis_coefficient (P : ℝ × ℝ [×d]→L[ℝ] ℝ)
    (s : Finset (Fin d)) (x y : ℝ) :
    P (s.piecewise (fun _ => (x, 0)) (fun _ => (0, y))) =
      x ^ s.card * y ^ (d - s.card) *
        P (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))) := by
  have h :
      s.piecewise (fun _ => (x, 0)) (fun _ => (0, y)) =
        fun i =>
          s.piecewise (fun _ => x) (fun _ => y) i •
            (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1)) i : ℝ × ℝ) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [h, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_piecewise, Finset.card_sdiff_of_subset (Finset.subset_univ s), smul_eq_mul]

private abbrev PowerIndex :=
  Σ k l : ℕ, {s : Finset (Fin (k + l)) // s.card = l}

private noncomputable def axisTerm
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (x y : ℝ) (i : PowerIndex) : ℝ :=
  P.changeOriginSeriesTerm i.1 i.2.1 i.2.2.val i.2.2.property
    (fun _ => (x, 0)) (fun _ => (0, y))

private theorem axisTerm_hasSum
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (x y : ℝ)
    (hr : (‖((x, 0) : ℝ × ℝ)‖₊ + ‖((0, y) : ℝ × ℝ)‖₊ : ℝ≥0∞) < P.radius) :
    HasSum (axisTerm P x y) (P.sum (x, y)) := by
  have hS : Summable (axisTerm P x y) := by
    refine Summable.of_nnnorm_bounded (P.changeOriginSeries_summable_aux₁ hr) ?_
    rintro ⟨k, l, s, hs⟩
    exact P.nnnorm_changeOriginSeriesTerm_apply_le k l s hs (x, 0) (0, y)
  let e : PowerIndex ≃ (Σ d : ℕ, Finset (Fin d)) := FormalMultilinearSeries.changeOriginIndexEquiv
  have hball : (x, y) ∈ Metric.eball (0 : ℝ × ℝ) P.radius := by
    apply mem_eball_zero_iff.mpr
    have hadd : (x, y) = (x, 0) + (0, y) := by ext <;> simp
    rw [hadd]
    exact lt_of_le_of_lt (by exact_mod_cast nnnorm_add_le (x, (0 : ℝ)) ((0 : ℝ), y)) hr
  refine e.symm.hasSum_iff.mp ?_
  refine HasSum.sigma_of_hasSum (P.hasSum hball) (fun d => ?_) (e.symm.summable_iff.mpr hS)
  have hxy : (fun _ : Fin d => (x, y)) = (fun _ => (x, (0 : ℝ))) + (fun _ => ((0 : ℝ), y)) := by
    funext i
    simp
  rw [hxy, (P d).map_add_univ]
  change HasSum (fun s : Finset (Fin d) => axisTerm P x y (e.symm ⟨d, s⟩)) _
  rw [show (fun s : Finset (Fin d) => axisTerm P x y (e.symm ⟨d, s⟩)) =
      fun s => P d (s.piecewise (fun _ => (x, 0)) (fun _ => (0, y))) by
    funext s
    exact P.changeOriginSeriesTerm_changeOriginIndexEquiv_symm d s]
  exact hasSum_fintype _

private theorem axisTerm_sum_fiber
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (x y : ℝ) (k l : ℕ) :
    (∑ s : {s : Finset (Fin (k + l)) // s.card = l}, axisTerm P x y ⟨k, l, s⟩) =
      x ^ l * bivariateCoefficient P l k * y ^ k := by
  have ht (s : {s : Finset (Fin (k + l)) // s.card = l}) :
      axisTerm P x y ⟨k, l, s⟩ =
        (x ^ l * y ^ k) * P (k + l) (s.val.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))) := by
    rw [axisTerm, P.changeOriginSeriesTerm_apply, piecewise_axis_coefficient,
      s.property, Nat.add_sub_cancel_right]
  simp_rw [ht, ← Finset.mul_sum]
  rw [bivariateCoefficient_eq_sum P (Nat.add_comm k l)]
  ring

private theorem bivariate_hasSum (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (x y : ℝ) (hr : (‖((x, 0) : ℝ × ℝ)‖₊ + ‖((0, y) : ℝ × ℝ)‖₊ : ℝ≥0∞) < P.radius) :
    HasSum (fun ij : ℕ × ℕ => x ^ ij.1 * bivariateCoefficient P ij.1 ij.2 * y ^ ij.2)
      (P.sum (x, y)) := by
  have h := axisTerm_hasSum P x y hr
  have h' := (Equiv.sigmaAssocProd (γ := fun k l : ℕ => {s : Finset (Fin (k + l)) // s.card = l})).hasSum_iff.mpr h
  have h'' : HasSum (fun ij : ℕ × ℕ => x ^ ij.2 * bivariateCoefficient P ij.2 ij.1 * y ^ ij.1)
      (P.sum (x, y)) := by
    apply h'.sigma
    intro ij
    obtain ⟨k, l⟩ := ij
    change HasSum (fun s => axisTerm P x y ⟨k, l, s⟩) _
    rw [← axisTerm_sum_fiber P x y k l]
    exact hasSum_fintype _
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h''

private theorem tendsto_square_ranges :
    Tendsto (fun n : ℕ => (Finset.range n) ×ˢ (Finset.range n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.sup (fun ij : ℕ × ℕ => max ij.1 ij.2) + 1)] with n hn
  intro ij hij
  have hs : max ij.1 ij.2 ≤ s.sup (fun ij : ℕ × ℕ => max ij.1 ij.2) :=
    Finset.le_sup (f := fun ij : ℕ × ℕ => max ij.1 ij.2) hij
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨by have := le_max_left ij.1 ij.2; omega, by have := le_max_right ij.1 ij.2; omega⟩

private theorem rectangular_taylor_limit
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (x y : ℝ)
    (hr : (‖((x, 0) : ℝ × ℝ)‖₊ + ‖((0, y) : ℝ × ℝ)‖₊ : ℝ≥0∞) < P.radius) :
    Tendsto (fun n : ℕ => ∑ p : Fin n, ∑ q : Fin n,
      x ^ p.val * bivariateCoefficient P p.val q.val * y ^ q.val) atTop (𝓝 (P.sum (x, y))) := by
  have h := (bivariate_hasSum P x y hr).comp tendsto_square_ranges
  apply h.congr'
  filter_upwards with n
  change (∑ ij ∈ (Finset.range n) ×ˢ (Finset.range n),
    x ^ ij.1 * bivariateCoefficient P ij.1 ij.2 * y ^ ij.2) = _
  rw [Finset.sum_product]
  rw [Fin.sum_univ_eq_sum_range (fun p : ℕ =>
    ∑ q : Fin n, x ^ p * bivariateCoefficient P p q.val * y ^ q.val)]
  apply Finset.sum_congr rfl
  intro p _
  exact (Fin.sum_univ_eq_sum_range (fun q : ℕ => x ^ p * bivariateCoefficient P p q * y ^ q) n).symm


/-- A positive bivariate Taylor coefficient matrix produces a positive kernel
on some open neighborhood of the center. -/
theorem positive_neighborhood_of_hasFPowerSeriesAt (K : ℝ → ℝ → ℝ) (c : ℝ)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c))
    (hPSD : CoefficientsPositive (bivariateCoefficient P)) :
    ∃ U : Set ℝ, IsOpen U ∧ c ∈ U ∧ PositiveOn K U := by
  obtain ⟨r, hP⟩ := hP
  obtain ⟨ρ, hρ0, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hρpos : 0 < (ρ : ℝ) := by
    exact_mod_cast hρ0
  let U := Metric.ball c ((ρ : ℝ) / 2)
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  refine positiveOn_of_coefficient_limits K c U (bivariateCoefficient P) hPSD ?_
  intro x hx y hy
  have hx' : ‖x - c‖ < (ρ : ℝ) / 2 := by
    simpa only [U, Metric.mem_ball, dist_eq_norm] using hx
  have hy' : ‖y - c‖ < (ρ : ℝ) / 2 := by
    simpa only [U, Metric.mem_ball, dist_eq_norm] using hy
  have hnorm : ‖x - c‖ + ‖y - c‖ < (ρ : ℝ) := by linarith
  have hnn : ‖x - c‖₊ + ‖y - c‖₊ < ρ := by exact_mod_cast hnorm
  have hr : (‖((x - c, 0) : ℝ × ℝ)‖₊ + ‖((0, y - c) : ℝ × ℝ)‖₊ : ℝ≥0∞) < r := by
    have hnonneg : (0 : ℝ≥0) ≤ ‖x - c‖₊ := zero_le
    simp only [Prod.nnnorm_def, nnnorm_zero, max_eq_left hnonneg, zero_max, ← ENNReal.coe_add]
    exact (ENNReal.coe_lt_coe.mpr hnn).trans hρ
  have hr' : (x - c, y - c) ∈ Metric.eball (0 : ℝ × ℝ) r := by
    apply mem_eball_zero_iff.mpr
    have hsplit : (x - c, y - c) = (x - c, 0) + (0, y - c) := by ext <;> simp
    rw [hsplit]
    exact lt_of_le_of_lt (by exact_mod_cast nnnorm_add_le (x - c, (0 : ℝ)) ((0 : ℝ), y - c)) hr
  have heq : K x y = P.sum (x - c, y - c) := by
    have h := hP.sum hr'
    change K (c + (x - c)) (c + (y - c)) = _ at h
    have hc (z : ℝ) : c + (z - c) = z := by ring
    simpa only [hc] using h
  rw [heq]
  exact rectangular_taylor_limit P (x - c) (y - c) (hr.trans_le hP.r_le)

/-- Local positivity of an analytic kernel is equivalent to positivity of its
bivariate Taylor coefficients at the center. -/
theorem coefficientsPositive_iff_positive_neighborhood_of_hasFPowerSeriesAt
    (K : ℝ → ℝ → ℝ) (c : ℝ) (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c)) :
    CoefficientsPositive (bivariateCoefficient P) ↔
      ∃ U : Set ℝ, IsOpen U ∧ c ∈ U ∧ PositiveOn K U := by
  constructor
  · exact positive_neighborhood_of_hasFPowerSeriesAt K c P hP
  · rintro ⟨U, hU, hc, hPSD⟩
    exact coefficientsPositive_of_hasFPowerSeriesAt K c U (hU.mem_nhds hc) hPSD P hP


private theorem coefficient_eq_weighted_derivative
    (K : ℝ → ℝ → ℝ) (c : ℝ)
    (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hP : HasFPowerSeriesAt (fun z : ℝ × ℝ => K z.1 z.2) P (c, c))
    {n : ℕ} (p q : Fin n) :
    bivariateCoefficient P p.val q.val =
      weightedSamples p q (fun x y => iteratedFDeriv ℝ (p.val + q.val)
        (fun z : ℝ × ℝ => K z.1 z.2) (c, c) (fun _ => (x, y))) /
      (((p.val + q.val).factorial : ℝ) * (p.val.factorial : ℝ) * (q.val.factorial : ℝ)) := by
  obtain ⟨r, hP⟩ := hP
  have hder (x y : ℝ) :
      iteratedFDeriv ℝ (p.val + q.val) (fun z : ℝ × ℝ => K z.1 z.2) (c, c) (fun _ => (x, y)) =
        ((p.val + q.val).factorial : ℝ) * P (p.val + q.val) (fun _ => (x, y)) := by
    rw [hP.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [Fintype.card_perm, nsmul_eq_mul]
  simp_rw [hder]
  have hw :
      weightedSamples p q (fun x y =>
        ((p.val + q.val).factorial : ℝ) * P (p.val + q.val) (fun _ => (x, y))) =
        ((p.val + q.val).factorial : ℝ) *
          weightedSamples p q (fun x y => P (p.val + q.val) (fun _ => (x, y))) := by
    simp only [weightedSamples, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hw, weightedSamples_homogeneous_order]
  have hne (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hne]

/-- Positive definiteness propagates locally throughout a connected open real interval
for a jointly analytic kernel. -/
theorem locally_positive_on_open_connected
    (K : ℝ → ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hK : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => K z.1 z.2) (J ×ˢ J))
    (hseed : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ J ∧ PositiveOn K U) :
    ∀ c ∈ J, ∃ U : Set ℝ, IsOpen U ∧ c ∈ U ∧ U ⊆ J ∧ PositiveOn K U := by
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hconn
  let KJ (x y : J) := K x y
  have ha (c : J) : AnalyticAt ℝ (fun z : ℝ × ℝ => K z.1 z.2) ((c : ℝ), (c : ℝ)) :=
    hK ((c : ℝ), (c : ℝ)) ⟨c.property, c.property⟩
  choose P hP using ha
  let C (c : J) := bivariateCoefficient (P c)
  have hcontinuous (p q : ℕ) : Continuous (fun c : J => C c p q) := by
    let n := max p q + 1
    let ep : Fin n := ⟨p, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let eq : Fin n := ⟨q, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have hder :
        Continuous (fun c : J => iteratedFDeriv ℝ (p + q) (fun z : ℝ × ℝ => K z.1 z.2)
          ((c : ℝ), (c : ℝ))) := by
      exact ((hK.iteratedFDeriv (p + q)).continuousOn).comp_continuous
        (continuous_subtype_val.prodMk continuous_subtype_val)
        (fun c => ⟨c.property, c.property⟩)
    unfold C
    simp_rw [show ∀ c : J, bivariateCoefficient (P c) p q =
        weightedSamples ep eq (fun x y => iteratedFDeriv ℝ (p + q)
          (fun z : ℝ × ℝ => K z.1 z.2) ((c : ℝ), (c : ℝ)) (fun _ => (x, y))) /
        (((p + q).factorial : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) from
      fun c => coefficient_eq_weighted_derivative K c (P c) (hP c) ep eq]
    unfold weightedSamples
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul ((continuous_eval_const _).comp hder)
  have hlocal (c : J) : CoefficientsPositive (C c) ↔
      ∃ U : Set J, IsOpen U ∧ c ∈ U ∧ PositiveOn KJ U := by
    constructor
    · intro hc
      obtain ⟨U, hU, hx, hpos⟩ :=
        positive_neighborhood_of_hasFPowerSeriesAt K c (P c) (hP c) hc
      refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hx, ?_⟩
      intro n x hxs
      exact hpos n (fun i => (x i).val) hxs
    · rintro ⟨U, hU, hc, hpos⟩
      let V := Subtype.val '' U
      have hV : IsOpen V := hJ.isOpenMap_subtype_val U hU
      have hcv : (c : ℝ) ∈ V := ⟨c, hc, rfl⟩
      refine coefficientsPositive_of_hasFPowerSeriesAt K c V (hV.mem_nhds hcv) ?_ (P c) (hP c)
      intro n x hx
      have hall (i : Fin n) : x i ∈ J := by
        obtain ⟨a, _, ha⟩ := hx i
        exact ha ▸ a.property
      let y : Fin n → J := fun i => ⟨x i, hall i⟩
      have hy (i : Fin n) : y i ∈ U := by
        obtain ⟨a, ha, hax⟩ := hx i
        exact (Subtype.ext hax : a = y i) ▸ ha
      exact hpos n y hy
  have hseedJ : ∃ U : Set J, IsOpen U ∧ U.Nonempty ∧ PositiveOn KJ U := by
    obtain ⟨U, hU, ⟨c, hc⟩, hUJ, hpos⟩ := hseed
    refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, ⟨⟨c, hUJ hc⟩, hc⟩, ?_⟩
    intro n x hx
    exact hpos n (fun i => (x i).val) hx
  intro c hc
  let x : J := ⟨c, hc⟩
  obtain ⟨U, hU, hxc, hp⟩ := locally_positive_everywhere KJ C hcontinuous hlocal hseedJ x
  let V := Subtype.val '' U
  refine ⟨V, hJ.isOpenMap_subtype_val U hU, ⟨x, hxc, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · intro n w hw
    have hg (i : Fin n) : w i ∈ J := by
      obtain ⟨z, _, hz⟩ := hw i
      exact hz ▸ z.property
    let wJ : Fin n → J := fun i => ⟨w i, hg i⟩
    have hwJ (i : Fin n) : wJ i ∈ U := by
      obtain ⟨z, hz, hr⟩ := hw i
      exact (Subtype.ext hr : z = wJ i) ▸ hz
    exact hp n wJ hwJ

/-- An analytic kernel positive on a nonempty open subset has nonnegative diagonal
throughout the connected open domain. -/
theorem diagonal_nonneg_on_open_connected
    (K : ℝ → ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hK : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => K z.1 z.2) (J ×ˢ J))
    (hseed : ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ J ∧ PositiveOn K U) :
    ∀ c ∈ J, 0 ≤ K c c := by
  intro c hc
  obtain ⟨U, _, hmem, _, hp⟩ := locally_positive_on_open_connected K J hJ hconn hK hseed c hc
  exact diagonal_nonneg_of_positiveOn hp hmem

end FerRenyiKernel
