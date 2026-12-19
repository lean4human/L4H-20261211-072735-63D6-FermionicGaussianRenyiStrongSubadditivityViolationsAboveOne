import RenyiNegativeLoewner
import RealSlopeGerm

open Set Filter
open scoped Topology

namespace FermionicRenyiAboveOne

def perturbNodes {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  x i + t * (i.val+1 : ℝ)

theorem perturbNodes_continuous {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (fun t => perturbNodes x t i) := by
  unfold perturbNodes
  fun_prop

theorem eventually_perturbNodes_ne {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), perturbNodes x t i ≠ perturbNodes x t j := by
  by_cases h : x i = x j
  · filter_upwards [self_mem_nhdsWithin] with t ht he
    have hreal : (i.val : ℝ) ≠ (j.val : ℝ) := by
      intro he'
      exact hne (Fin.ext (by exact_mod_cast he'))
    have ht0 : t ≠ 0 := ht
    unfold perturbNodes at he
    rw [h] at he
    have hh : t * ((i.val : ℝ)+1) = t * ((j.val : ℝ)+1) := add_left_cancel he
    exact hreal (add_right_cancel ((mul_left_cancel₀ ht0) hh))
  · have ht : ContinuousAt (fun t => perturbNodes x t i - perturbNodes x t j) 0 :=
      ((perturbNodes_continuous x i).sub (perturbNodes_continuous x j)).continuousAt
    have h0 : perturbNodes x 0 i - perturbNodes x 0 j ≠ 0 := by simpa [perturbNodes] using sub_ne_zero.mpr h
    filter_upwards [(ht.eventually_ne h0).filter_mono nhdsWithin_le_nhds] with t ht'
    exact sub_ne_zero.mp ht'

theorem eventually_perturbNodes_nonzero {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), perturbNodes x t i ≠ 0 := by
  by_cases h : x i = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [perturbNodes, h, zero_add]
    exact mul_ne_zero ht (by positivity)
  · have h0 : perturbNodes x 0 i ≠ 0 := by simpa [perturbNodes] using h
    exact ((perturbNodes_continuous x i).continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

/-- Perturb all nodes by different velocities. Any strict failure of
    semidefiniteness persists, and the nodes can avoid zero and coincidences. -/
theorem exists_distinct_negative_nodes {K : ℝ → ℝ → ℝ} {δ : ℝ} {n : ℕ} (xs : Fin n → ℝ)
    (hxs : ∀ i, |xs i| < δ)
    (hcont : ∀ i j, ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2) (xs i,xs j))
    (hbad : ¬ (Matrix.of fun i j => K (xs i) (xs j)).PosSemidef) :
    ∃ ys : Fin n → ℝ, Function.Injective ys ∧ (∀ i, ys i ≠ 0 ∧ |ys i| < δ) ∧
      ¬ (Matrix.of fun i j => K (ys i) (ys j)).PosSemidef := by
  let M (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => K (perturbNodes xs t i) (perturbNodes xs t j)
  have hM : ContinuousAt M 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hpair := ((perturbNodes_continuous xs i).prodMk (perturbNodes_continuous xs j)).continuousAt (x := 0)
    have hbase : (perturbNodes xs 0 i, perturbNodes xs 0 j) = (xs i,xs j) := by simp [perturbNodes]
    have hk : ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2)
        (perturbNodes xs 0 i, perturbNodes xs 0 j) := by
      rw [hbase]
      exact hcont i j
    exact ContinuousAt.comp (f := fun t => (perturbNodes xs t i, perturbNodes xs t j))
      (g := fun p : ℝ × ℝ => K p.1 p.2) hk hpair
  have hrM : ¬ (M 0).PosSemidef := by simpa [M, perturbNodes] using hbad
  have hbadAt : ∀ᶠ t in 𝓝 (0 : ℝ), ¬ (M t).PosSemidef :=
    hM (Matrix.posSemidef_is_closed.isOpen_compl.mem_nhds hrM)
  have hbadEv : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬ (M t).PosSemidef :=
    hbadAt.filter_mono nhdsWithin_le_nhds
  have hInj : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Injective (perturbNodes xs t) := by
    have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ∀ i j, i ≠ j → perturbNodes xs t i ≠ perturbNodes xs t j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases h : i = j
      · exact Eventually.of_forall (fun t ht => (ht h).elim)
      · exact (eventually_perturbNodes_ne xs h).mono (fun _ hn _ => hn)
    filter_upwards [hp] with t ht i j he
    by_contra h
    exact ht i j h he
  have hIn : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ∀ i, perturbNodes xs t i ≠ 0 ∧ |perturbNodes xs t i| < δ := by
    apply eventually_all.mpr
    intro i
    have hC := (perturbNodes_continuous xs i).abs.continuousAt (x := 0)
    have hx0 : |perturbNodes xs 0 i| < δ := by simpa [perturbNodes] using hxs i
    have hSmall : ∀ᶠ t in 𝓝 (0 : ℝ), |perturbNodes xs t i| < δ :=
      hC (gt_mem_nhds hx0)
    exact (eventually_perturbNodes_nonzero xs i).and
      (hSmall.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hb,hn⟩ := (hInj.and (hIn.and hbadEv)).exists
  exact ⟨perturbNodes xs t,ht,hb,hn⟩


theorem centeredRealDifference_has_negative_distinct_nodes (α : ℝ) (hα : 1 < α)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (ys : Fin n → ℝ), Function.Injective ys ∧
      (∀ i, ys i ≠ 0 ∧ |ys i| < δ) ∧
      ¬ (Matrix.of fun i j => dslope (centeredRealDifference α) (ys i) (ys j)).PosSemidef := by
  obtain ⟨G,hG,he⟩ := centeredNumerator_factor α hα
  have h₀ := (centeredFactor_odd hG he).1
  obtain ⟨r,hr,hEq⟩ := Metric.eventually_nhds_iff.mp (centeredFactor_real h₀ he)
  obtain ⟨W,hWo,hWm,hW⟩ := FerRenyiKernel.analyticOnNhd_realSlope_of_germ G hG
  obtain ⟨s,hs,hWs⟩ := Metric.isOpen_iff.mp hWo (0,0) hWm
  let u := min δ (min r s)
  have hu : 0 < u := lt_min hδ (lt_min hr hs)
  have hur : u ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hus : u ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  let V : Set ℝ := Metric.ball 0 r
  have hAgree : EqOn (fun x : ℝ => (G (x : ℂ)).re) (centeredRealDifference α) V := by
    intro x hx
    change (G (x : ℂ)).re = _
    rw [hEq (Metric.mem_ball.mp hx), Complex.ofReal_re]
  have hc (a b : ℝ) (ha : |a| < u) (hb : |b| < u) :
      ContinuousAt (fun q : ℝ × ℝ => dslope (centeredRealDifference α) q.1 q.2) (a,b) := by
    have hp : (a,b) ∈ W := by
      apply hWs
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · simpa only [Real.dist_eq, sub_zero] using ha.trans_le hus
      · simpa only [Real.dist_eq, sub_zero] using hb.trans_le hus
    have hV : V ×ˢ V ∈ 𝓝 (a,b) := by
      apply (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      exact ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha.trans_le hur,
        by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hb.trans_le hur⟩
    apply (hW _ hp).continuousAt.congr
    filter_upwards [hV] with z hz
    exact dslope_eqOn_open Metric.isOpen_ball hAgree hz.1 hz.2
  obtain ⟨n,xs,hxs,hbad⟩ := centeredRealDifference_negative_matrix α hα u hu
  obtain ⟨ys,hi,hn,hBad⟩ := exists_distinct_negative_nodes xs hxs (fun i j => hc _ _ (hxs i) (hxs j)) hbad
  exact ⟨n,ys,hi,fun i => ⟨(hn i).1, (hn i).2.trans_le (min_le_left _ _)⟩,hBad⟩

end FermionicRenyiAboveOne
