import ArrowheadPolynomial
import Mathlib.Analysis.Asymptotics.Lemmas

open Filter Asymptotics
open scoped Topology BigOperators

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem quadratic_remainder {l : Filter ℝ} {g : ℝ → ℝ} {q : ℝ}
    (hne : ∀ᶠ t in l, t ≠ 0) (hq : Tendsto (fun t => g t / t^2) l (𝓝 q)) :
    (fun t => g t - t^2 * q) =o[l] (fun t => t^2) := by
  have hnonzero : ∀ᶠ t in l, t^2 ≠ 0 := hne.mono fun _ ht => pow_ne_zero _ ht
  apply isLittleO_of_tendsto' (hnonzero.mono fun _ ht hz => (ht hz).elim)
  have hzero : Tendsto (fun t => g t / t^2 - q) l (𝓝 0) := by
    simpa only [sub_self] using hq.sub (tendsto_const_nhds (x := q))
  refine hzero.congr' ?_
  filter_upwards [hne] with t ht
  field_simp [ht]

omit [DecidableEq ι] in
/-- The two leading coefficients of a central root are forced by its limiting value. -/
theorem arrowhead_center_taylor
    (s : ℝ) (b p : ι → ℝ) (hb : ∀ i, s ≠ b i)
    {l : Filter ℝ} {root : ℝ → ℝ}
    (hlim : Tendsto root l (𝓝 s)) (hne : ∀ᶠ t in l, t ≠ 0)
    (hroot : ∀ᶠ t in l, root t - s = t * ∑ i, p i / (root t - b i)) :
    let first := ∑ i, p i / (s - b i)
    let second := first * ∑ i, -p i / (s - b i)^2
    Tendsto (fun t => (root t - s) / t) l (𝓝 first) ∧
      (fun t => root t - s - t * first - t^2 * second) =o[l] (fun t => t^2) := by
  dsimp only
  have hfirst : Tendsto (fun t => (root t - s) / t) l (𝓝 (∑ i, p i / (s - b i))) := by
    have hsum : Tendsto (fun t => ∑ i, p i / (root t - b i)) l
        (𝓝 (∑ i, p i / (s - b i))) :=
      tendsto_finsetSum _ fun i _ =>
        tendsto_const_nhds.div (hlim.sub tendsto_const_nhds) (sub_ne_zero.mpr (hb i))
    refine hsum.congr' ?_
    filter_upwards [hroot, hne] with t ht htn
    rw [ht]
    field_simp
  refine ⟨hfirst, ?_⟩
  have hsum₂ : Tendsto (fun t => ∑ i, -p i / ((root t - b i) * (s - b i))) l
      (𝓝 (∑ i, -p i / (s - b i)^2)) := by
    apply tendsto_finsetSum
    intro i _
    rw [pow_two]
    exact tendsto_const_nhds.div ((hlim.sub tendsto_const_nhds).mul tendsto_const_nhds)
      (mul_ne_zero (sub_ne_zero.mpr (hb i)) (sub_ne_zero.mpr (hb i)))
  have hAway : ∀ᶠ t in l, ∀ i, root t ≠ b i :=
    Filter.eventually_all.mpr fun i => hlim.eventually (eventually_ne_nhds (hb i))
  have hsecond :
      Tendsto (fun t => (root t - s - t * (∑ i, p i / (s - b i))) / t^2) l
        (𝓝 ((∑ i, p i / (s - b i)) * ∑ i, -p i / (s - b i)^2)) := by
    refine (hfirst.mul hsum₂).congr' ?_
    filter_upwards [hroot, hne, hAway] with t ht htn htAway
    rw [ht, ← mul_sub, ← Finset.sum_sub_distrib]
    apply Eq.symm
    have hsum :
        (∑ i, (p i / (root t - b i) - p i / (s - b i))) =
          (root t - s) * (∑ i, -p i / ((root t - b i) * (s - b i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [sub_ne_zero.mpr (htAway i), sub_ne_zero.mpr (hb i)]
      ring
    rw [hsum, ← ht]
    field_simp
  exact quadratic_remainder hne hsecond

/-- The central expansion applies to a characteristic root for any row and column
    whose coordinatewise products are the parameter times the prescribed weights. -/
theorem arrowhead_center_root_taylor
    (s : ℝ) (b p : ι → ℝ) (hb : ∀ i, s ≠ b i)
    {l : Filter ℝ} {root : ℝ → ℝ} (row col : ℝ → ι → ℝ)
    (hlim : Tendsto root l (𝓝 s)) (hne : ∀ᶠ t in l, t ≠ 0)
    (hc : ∀ᶠ t in l, ∀ i, row t i * col t i = t * p i)
    (hroot : ∀ᶠ t in l, (arrowhead s b (row t) (col t)).charpoly.eval (root t) = 0) :
    let first := ∑ i, p i / (s - b i)
    let second := first * ∑ i, -p i / (s - b i)^2
    Tendsto (fun t => (root t - s) / t) l (𝓝 first) ∧
      (fun t => root t - s - t * first - t^2 * second) =o[l] (fun t => t^2) := by
  apply arrowhead_center_taylor s b p hb hlim hne
  have hAway : ∀ᶠ t in l, ∀ i, root t ≠ b i :=
    Filter.eventually_all.mpr fun i => hlim.eventually (eventually_ne_nhds (hb i))
  filter_upwards [hc, hroot, hAway] with t hc' hr hAway'
  rw [(arrowhead_root_center s (root t) b (row t) (col t) hAway').mp hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc' i, mul_div_assoc]

/-- The two leading coefficients of a root converging to one of the peripheral entries. -/
theorem arrowhead_peripheral_taylor
    (s : ℝ) (b p : ι → ℝ) (i : ι) (hs : b i ≠ s) (hb : ∀ j, j ≠ i → b i ≠ b j)
    {l : Filter ℝ} {root : ℝ → ℝ}
    (htend : Tendsto (fun t : ℝ => t) l (𝓝 0))
    (hlim : Tendsto root l (𝓝 (b i))) (hne : ∀ᶠ t in l, t ≠ 0)
    (hroot : ∀ᶠ t in l, (root t - b i) *
      (root t - s - t * ∑ j ∈ Finset.univ.erase i, p j / (root t - b j)) = t * p i) :
    let first := p i / (b i - s)
    let second := p i * ((∑ j ∈ Finset.univ.erase i, p j / (b i - b j)) - first) /
      (b i - s)^2
    Tendsto (fun t => (root t - b i) / t) l (𝓝 first) ∧
      (fun t => root t - b i - t * first - t^2 * second) =o[l] (fun t => t^2) := by
  dsimp only
  let r := b i - s
  let S (z : ℝ) := ∑ j ∈ Finset.univ.erase i, p j / (z - b j)
  let D (t : ℝ) := root t - s - t * S (root t)
  have hr : r ≠ 0 := sub_ne_zero.mpr hs
  have hsum : Tendsto (fun t => S (root t)) l (𝓝 (S (b i))) := by
    apply tendsto_finsetSum
    intro j hj
    exact tendsto_const_nhds.div (hlim.sub tendsto_const_nhds)
      (sub_ne_zero.mpr (hb j (Finset.ne_of_mem_erase hj)))
  have hD : Tendsto D l (𝓝 r) := by
    simpa only [zero_mul, sub_zero] using (hlim.sub (tendsto_const_nhds (x := s))).sub
      (htend.mul hsum)
  have hDaway : ∀ᶠ t in l, D t ≠ 0 := hD.eventually (eventually_ne_nhds hr)
  change (∀ᶠ t in l, (root t - b i) * D t = t * p i) at hroot
  have hfirst : Tendsto (fun t => (root t - b i) / t) l (𝓝 (p i / r)) := by
    refine (tendsto_const_nhds.div hD hr).congr' ?_
    filter_upwards [hroot, hne, hDaway] with t he ht hd
    change p i / D t = (root t - b i) / t
    have hδ : root t - b i = t * p i / D t := (eq_div_iff hd).mpr he
    rw [hδ]
    field_simp
  refine ⟨hfirst, quadratic_remainder hne ?_⟩
  have hquot :=
    ((tendsto_const_nhds (x := p i)).mul (hsum.sub hfirst)).div
      ((tendsto_const_nhds (x := r)).mul hD) (mul_ne_zero hr hr)
  rw [← pow_two] at hquot
  refine hquot.congr' ?_
  filter_upwards [hroot, hne, hDaway] with t he ht hd
  let B := root t - b i
  change p i * (S (root t) - B / t) / (r * D t) =
    (B - t * (p i / r)) / t^2
  calc
    _ = (t * p i) * (t * S (root t) - B) / (r * D t * t^2) := by
      field_simp [hr, hd, ht]
    _ = (B * D t) * (t * S (root t) - B) / (r * D t * t^2) := by
      rw [← he]
    _ = (B - (B * D t) / r) / t^2 := by
      field_simp [hr, hd, ht]
      dsimp only [B, D, r]
      ring
    _ = _ := by rw [he, mul_div_assoc]

/-- The peripheral expansion applies to the exact characteristic root, even when its
    matching coupling vanishes. -/
theorem arrowhead_peripheral_root_taylor
    (s : ℝ) (b p : ι → ℝ) (i : ι) (hs : b i ≠ s) (hb : ∀ j, j ≠ i → b i ≠ b j)
    {l : Filter ℝ} {root : ℝ → ℝ} (row col : ℝ → ι → ℝ)
    (htend : Tendsto (fun t : ℝ => t) l (𝓝 0))
    (hlim : Tendsto root l (𝓝 (b i))) (hne : ∀ᶠ t in l, t ≠ 0)
    (hc : ∀ᶠ t in l, ∀ j, row t j * col t j = t * p j)
    (hroot : ∀ᶠ t in l, (arrowhead s b (row t) (col t)).charpoly.eval (root t) = 0) :
    let first := p i / (b i - s)
    let second := p i * ((∑ j ∈ Finset.univ.erase i, p j / (b i - b j)) - first) /
      (b i - s)^2
    Tendsto (fun t => (root t - b i) / t) l (𝓝 first) ∧
      (fun t => root t - b i - t * first - t^2 * second) =o[l] (fun t => t^2) := by
  apply arrowhead_peripheral_taylor s b p i hs hb htend hlim hne
  have hAway : ∀ᶠ t in l, ∀ j, j ≠ i → root t ≠ b j := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact Filter.Eventually.of_forall fun _ hne' => (hne' h).elim
    · exact (hlim.eventually (eventually_ne_nhds (hb j h))).mono fun _ hz _ => hz
  filter_upwards [hc, hroot, hAway] with t hc' he hAway'
  have h := (arrowhead_root_peripheral s (root t) b (row t) (col t) i hAway').mp he
  rw [hc' i] at h
  rw [← h, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [hc' j, mul_div_assoc]

end FermionicRenyiAboveOne
