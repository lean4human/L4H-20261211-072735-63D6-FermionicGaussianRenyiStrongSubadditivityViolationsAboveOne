import ArrowheadPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Polynomial
open scoped Topology BigOperators

namespace FermionicRenyiAboveOne

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

private theorem base_intervals (d : ι → ℝ) (hd : Function.Injective d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      (∀ i j, i ≠ j → 2*r < dist (d i) (d j)) ∧
      ∀ i, (∏ j, (d i - r - d j)) * (∏ j, (d i + r - d j)) < 0 := by
  let q (i : ι) (x : ℝ) := ∏ j ∈ Finset.univ.erase i, (x - d j)
  have hq (i : ι) : q i (d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (fun he => (Finset.ne_of_mem_erase hj) (hd he).symm)
  have hcont (i : ι) : Continuous (q i) :=
    continuous_finsetProd _ (fun j _ => continuous_id.sub continuous_const)
  have hprod (i : ι) : ∀ᶠ r : ℝ in 𝓝 0, 0 < q i (d i-r) * q i (d i+r) := by
    have h : Continuous (fun r => q i (d i-r) * q i (d i+r)) :=
      ((hcont i).comp (continuous_const.sub continuous_id)).mul
        ((hcont i).comp (continuous_const.add continuous_id))
    have hp : 0 < (q i (d i-0) * q i (d i+0)) := by
      simpa only [sub_zero, add_zero, ← pow_two] using sq_pos_of_ne_zero (hq i)
    exact h.continuousAt.tendsto.eventually (Ioi_mem_nhds hp)
  have hsep : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → 2*r < dist (d i) (d j) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hn => (hn hij).elim
    · have hn : 0 < dist (d i) (d j) := dist_pos.mpr (fun he => hij (hd he))
      filter_upwards [Iio_mem_nhds (half_pos hn)] with r hr _
      change r < dist (d i) (d j) / 2 at hr
      linarith
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝 0, r < ε := Iio_mem_nhds hε
  have hrlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε := hlt.filter_mono nhdsWithin_le_nhds
  have hBoth : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r < ε ∧ (∀ i j, i ≠ j → 2*r < dist (d i) (d j)) ∧
        ∀ i, 0 < q i (d i-r) * q i (d i+r) :=
    hrpos.and (hrlt.and ((hsep.filter_mono nhdsWithin_le_nhds).and
      ((Filter.eventually_all.mpr hprod).filter_mono nhdsWithin_le_nhds)))
  obtain ⟨r, hr, hlt, hseparation, hsign⟩ := hBoth.exists
  refine ⟨r, hr, hlt, hseparation, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => d i-r-d j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => d i+r-d j) (Finset.mem_univ i)]
  change ((d i-r-d i) * q i (d i-r)) * ((d i+r-d i) * q i (d i+r)) < 0
  calc
    _ = -(r^2) * (q i (d i-r) * q i (d i+r)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr)) (hsign i)

omit [DecidableEq ι] in
private theorem eventually_roots_in_intervals (P : α → ℝ[X]) (d : ι → ℝ)
    {l : Filter α} (hEval : ∀ z, Tendsto (fun t => (P t).eval z) l (𝓝 (∏ i, (z - d i))))
    {r : ℝ} (hr : 0 < r)
    (hsign : ∀ i, (∏ j, (d i-r-d j)) * (∏ j, (d i+r-d j)) < 0) :
    ∀ᶠ t in l, ∀ i, ∃ x, dist x (d i) ≤ r ∧ (P t).eval x = 0 := by
  apply Filter.eventually_all.mpr
  intro i
  have hmul := (hEval (d i-r)).mul (hEval (d i+r))
  filter_upwards [hmul.eventually (Iio_mem_nhds (hsign i))] with t ht
  have hlt : d i-r ≤ d i+r := by linarith
  have hcontinuous : ContinuousOn (fun x => (P t).eval x) (Set.Icc (d i-r) (d i+r)) :=
    (P t).continuous.continuousOn
  have hroot : (0 : ℝ) ∈ (fun x => (P t).eval x) '' Set.Icc (d i-r) (d i+r) := by
    rcases mul_neg_iff.mp ht with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hlt hcontinuous ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hlt hcontinuous ⟨ha.le, hb.le⟩
  obtain ⟨x, hx, he⟩ := hroot
  refine ⟨x, ?_, he⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

omit [Fintype ι] in
private theorem roots_in_intervals_injective (d u : ι → ℝ) {r : ℝ}
    (hsep : ∀ i j, i ≠ j → 2*r < dist (d i) (d j))
    (hu : ∀ i, dist (u i) (d i) ≤ r) : Function.Injective u := by
  intro i j he
  by_contra! hn
  have hi := hu i
  have hj := hu j
  have htriangle := dist_triangle (d i) (u i) (d j)
  rw [dist_comm (d i) (u i)] at htriangle
  rw [he] at htriangle hi
  linarith [hsep i j hn]

omit [DecidableEq ι] in
private theorem polynomial_eq_prod_of_roots (p : ℝ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = Fintype.card ι) (u : ι → ℝ) (hu : Function.Injective u)
    (hroot : ∀ i, p.eval (u i) = 0) : p = ∏ i, (X - C (u i)) := by
  let S := Finset.univ.image u
  have hcard : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hu]
    simp
  have hr : p.roots = S.val :=
    p.roots_eq_of_natDegree_le_card_of_ne_zero
      (fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hroot i)
      (hdeg.trans hcard.symm).le hp.ne_zero
  have hcr : p.roots.card = p.natDegree := by
    rw [hr]
    exact hcard.trans hdeg.symm
  calc
    p = (p.roots.map fun x => X - C x).prod :=
      (p.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcr).symm
    _ = _ := by
      rw [hr]
      exact Finset.prod_image (fun _ _ _ _ he => hu he)

/-- A real monic polynomial family converging in evaluation to a product of distinct
    linear factors has a matching family of simple real roots. -/
theorem polynomial_simple_root_matching (P : α → ℝ[X]) (d : ι → ℝ)
    (hd : Function.Injective d) {l : Filter α}
    (hEval : ∀ z, Tendsto (fun t => (P t).eval z) l (𝓝 (∏ i, (z - d i))))
    (hMonic : ∀ t, (P t).Monic) (hDeg : ∀ t, (P t).natDegree = Fintype.card ι) :
    ∃ u : α → ι → ℝ, (∀ i, Tendsto (fun t => u t i) l (𝓝 (d i))) ∧
      ∀ᶠ t in l, Function.Injective (u t) ∧ P t = ∏ i, (X - C (u t i)) := by
  classical
  obtain ⟨r, hr, _, hsep, hsign⟩ := base_intervals d hd (show 0 < (1 : ℝ) by norm_num)
  let u (t : α) (i : ι) : ℝ :=
    if h : ∃ x, dist x (d i) ≤ r ∧ (P t).eval x = 0 then Classical.choose h else d i
  have hu : ∀ᶠ t in l, ∀ i, dist (u t i) (d i) ≤ r ∧ (P t).eval (u t i) = 0 := by
    filter_upwards [eventually_roots_in_intervals P d hEval hr hsign] with t ht
    intro i
    simpa only [u, dite_eq_left (ht i)] using Classical.choose_spec (ht i)
  have hFactor : ∀ᶠ t in l, Function.Injective (u t) ∧ P t = ∏ i, (X - C (u t i)) := by
    filter_upwards [hu] with t ht
    have hi := roots_in_intervals_injective d (u t) hsep (fun i => (ht i).1)
    exact ⟨hi, polynomial_eq_prod_of_roots (P t) (hMonic t) (hDeg t) _ hi (fun i => (ht i).2)⟩
  refine ⟨u, fun i => ?_, hFactor⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, hvlt, _, hvsign⟩ := base_intervals d hd (lt_min hε hr)
  filter_upwards [hu, hFactor, eventually_roots_in_intervals P d hEval hv hvsign] with t ht hf hy
  obtain ⟨y, hyd, hzero⟩ := hy i
  rw [hf.2, Polynomial.eval_prod] at hzero
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hyeq : y = u t j := sub_eq_zero.mp (by simpa using hj)
  have hij : i = j := by
    by_contra! hne
    have htri := dist_triangle (d i) y (d j)
    rw [dist_comm (d i) y, hyeq] at htri
    rw [hyeq] at hyd
    exact (not_lt_of_ge (by linarith [htri, (ht j).1, hyd, (lt_min_iff.mp hvlt).2]))
      (hsep i j hne)
  subst j
  rw [hyeq] at hyd
  exact hyd.trans_lt ((lt_min_iff.mp hvlt).1)

/-- Real matrices converging entrywise to a diagonal matrix with pairwise distinct
    entries have one simple real eigenvalue converging to each diagonal entry. -/
theorem matrix_simple_diagonal_root_matching (M : α → Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : Function.Injective d) {l : Filter α}
    (hlim : ∀ i j, Tendsto (fun t => M t i j) l (𝓝 (Matrix.diagonal d i j))) :
    ∃ u : α → ι → ℝ, (∀ i, Tendsto (fun t => u t i) l (𝓝 (d i))) ∧
      ∀ᶠ t in l, Function.Injective (u t) ∧ (M t).charpoly = ∏ i, (X - C (u t i)) := by
  apply polynomial_simple_root_matching (fun t => (M t).charpoly) d hd
    (l := l) ?_ (fun t => Matrix.charpoly_monic _) (fun t => Matrix.charpoly_natDegree_eq_dim _)
  intro z
  have hM : Tendsto M l (𝓝 (Matrix.diagonal d)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim i j
  have hdet : Continuous (fun A : Matrix ι ι ℝ => A.det) := continuous_id.matrix_det
  have he := hdet.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := Matrix.scalar ι z)).sub hM)
  simpa only [Function.comp_def, ← Matrix.eval_charpoly, Matrix.charpoly_diagonal, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using he

/-- For an arrowhead family, convergence of the coupling products to zero is
    enough to match each root with its unperturbed diagonal value. -/
theorem arrowhead_simple_root_matching (s : ℝ) (b p : ι → ℝ)
    (hb : Function.Injective b) (hs : ∀ i, s ≠ b i)
    (row col : ℝ → ι → ℝ) {l : Filter ℝ}
    (htend : Tendsto (fun t : ℝ => t) l (𝓝 0))
    (hc : ∀ᶠ t in l, ∀ i, row t i * col t i = t * p i) :
    ∃ u : ℝ → (Unit ⊕ ι) → ℝ,
      Tendsto (fun t => u t (.inl ())) l (𝓝 s) ∧
      (∀ i, Tendsto (fun t => u t (.inr i)) l (𝓝 (b i))) ∧
      ∀ᶠ t in l, Function.Injective (u t) ∧
        (arrowhead s b (row t) (col t)).charpoly = ∏ i, (X - C (u t i)) := by
  let d : Unit ⊕ ι → ℝ := Sum.elim (fun _ => s) b
  have hinj : Function.Injective d := by
    intro i j h
    rcases i with a | i <;> rcases j with c | j
    · cases a
      cases c
      rfl
    · exact (hs j h).elim
    · exact (hs i h.symm).elim
    · exact congrArg Sum.inr (hb h)
  let P (t : ℝ) := (arrowhead s b (row t) (col t)).charpoly
  have hEval (z : ℝ) :
      Tendsto (fun t => (P t).eval z) l (𝓝 (∏ i, (z - d i))) := by
    let a := (z - s) * ∏ i, (z - b i)
    let c := ∑ i, p i * ∏ j ∈ Finset.univ.erase i, (z - b j)
    have he : Tendsto (fun t => a - t * c) l (𝓝 a) := by
      simpa only [zero_mul, sub_zero] using
        (tendsto_const_nhds (x := a)).sub (htend.mul (tendsto_const_nhds (x := c)))
    have hprod : (∏ i, (z - d i)) = a := by
      rw [Fintype.prod_sum_type]
      simp [d, a]
    rw [hprod]
    refine he.congr' ?_
    filter_upwards [hc] with t ht
    simp only [P, a, c, arrowhead_eval_charpoly, ht, Finset.mul_sum, mul_assoc]
  obtain ⟨u, hu, hf⟩ := polynomial_simple_root_matching P d hinj hEval
    (fun t => Matrix.charpoly_monic _) (fun t => Matrix.charpoly_natDegree_eq_dim _)
  exact ⟨u, hu (.inl ()), fun i => hu (.inr i), hf⟩

end FermionicRenyiAboveOne
