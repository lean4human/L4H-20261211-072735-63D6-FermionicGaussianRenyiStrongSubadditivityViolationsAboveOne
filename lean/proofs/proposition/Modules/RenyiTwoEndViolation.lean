import ArrowheadOccupationExpansion
import RenyiKernelWitness

open Set Filter Asymptotics Matrix
open scoped Topology

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def twoEndDeficit (α s : ℝ) (b u v : ι → ℝ) : ℝ :=
  arrowheadEntropy α s b u + arrowheadEntropy α s b v -
    symmetricSpectralSum (occupationRenyi α) (twoEndStar s b u v) (twoEndStar_transpose s b u v) -
      ∑ i, occupationRenyi α (b i)

noncomputable def positiveWeights (w : ι → ℝ) (i : ι) := 2 * max (w i) 0
noncomputable def negativeWeights (w : ι → ℝ) (i : ι) := 2 * max (-w i) 0

omit [DecidableEq ι] in
theorem arrowheadFirst_signed (s : ℝ) (b w : ι → ℝ) (g : ℝ → ℝ) :
    2 * arrowheadTraceFirst s b g (fun i => |w i|) -
      arrowheadTraceFirst s b g (positiveWeights w) -
      arrowheadTraceFirst s b g (negativeWeights w) = 0 := by
  have hp (i : ι) : 2*|w i| = positiveWeights w i + negativeWeights w i := by
    unfold positiveWeights negativeWeights
    by_cases h : 0 ≤ w i
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · have hn := le_of_lt (lt_of_not_ge h)
      rw [abs_of_nonpos hn, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
      ring
  unfold arrowheadTraceFirst
  have hsum₁ : 2*(∑ i, |w i|/(s-b i)) =
      (∑ i, positiveWeights w i/(s-b i)) + ∑ i, negativeWeights w i/(s-b i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_div_assoc, hp i, add_div]
  have hsum₂ : 2*(∑ i, g (b i)*(|w i|/(b i-s))) =
      (∑ i, g (b i)*(positiveWeights w i/(b i-s))) +
        ∑ i, g (b i)*(negativeWeights w i/(b i-s)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = g (b i)*((2*|w i|)/(b i-s)) := by ring
      _ = _ := by rw [hp i, add_div, mul_add]
  rw [mul_add, mul_left_comm (2 : ℝ) (g s), hsum₁, hsum₂]
  ring

/-- A negative quadratic witness produces a strict finite spectral-entropy
    deficit with the full occupation spectrum inside the unit interval. -/
theorem renyi_twoEnd_violation_of_witness (α : ℝ) (hα : 1 < α) (y w : ι → ℝ)
    (hy : Function.Injective y) (hyn : ∀ i, y i ≠ 0)
    (hylo : ∀ i, -1/2 < y i) (hyhi : ∀ i, y i < 1/2)
    (hneg : (∑ i, ∑ j, w i*w j*dslope (centeredRealDifference α) (y i) (y j)) < 0) :
    let b := fun i => 1/2+y i
    ∃ u v : ι → ℝ, twoEndDeficit α (1/2) b u v < 0 ∧
      (∀ k, (hermitian_of_real_symmetric (twoEndStar_transpose (1/2) b u v)).eigenvalues k ∈ Ioo 0 1) := by
  classical
  intro b
  let s : ℝ := 1/2
  let l := 𝓝[>] (0 : ℝ)
  have hlNeBot : l.NeBot := by dsimp [l]; infer_instance
  have htpos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have htne : ∀ᶠ t in l, t ≠ 0 := htpos.mono (fun t h => h.ne')
  have htend : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hs : s ∈ Ioo 0 1 := by norm_num [s]
  have hb (i : ι) : b i ∈ Ioo 0 1 := ⟨by dsimp [b]; linarith [hylo i],
    by dsimp [b]; linarith [hyhi i]⟩
  have hbi : Function.Injective b := fun _ _ h => hy (add_left_cancel h)
  have hbs (i : ι) : s ≠ b i := by
    intro h
    apply hyn i
    dsimp [s,b] at h
    linarith
  let g := binaryRenyiDerivative α
  let u (t : ℝ) (i : ι) := Real.sqrt (t*|w i|)
  let v (t : ℝ) (i : ι) := if 0 ≤ w i then u t i else -u t i
  let aP (t : ℝ) (i : ι) := hadamardScale * (u t i + v t i)
  let aN (t : ℝ) (i : ι) := hadamardScale * (u t i - v t i)
  have uvP (t : ℝ) (i : ι) (h : 0 ≤ w i) : v t i = u t i := ite_eq_left h
  have uvN (t : ℝ) (i : ι) (h : ¬0 ≤ w i) : v t i = -u t i := ite_eq_right h
  have huSq (t : ℝ) (h : 0 < t) (i : ι) : u t i*u t i = t*|w i| := by
    rw [← pow_two]
    exact Real.sq_sqrt (mul_nonneg h.le (abs_nonneg _))
  have hvSq (t : ℝ) (h : 0 < t) (i : ι) : v t i*v t i = t*|w i| := by
    by_cases hsgn : 0 ≤ w i
    · rw [uvP t i hsgn, huSq t h]
    · rw [uvN t i hsgn, neg_mul_neg, huSq t h]
  have hP (t : ℝ) (h : 0 < t) (i : ι) : aP t i*aP t i = t*positiveWeights w i := by
    dsimp only [aP,positiveWeights]
    by_cases hsgn : 0 ≤ w i
    · rw [uvP t i hsgn, max_eq_left hsgn, ← pow_two, mul_pow, hadamardScale_sq]
      have hu := huSq t h i
      rw [abs_of_nonneg hsgn] at hu
      nlinarith [hu]
    · simp only [uvN t i hsgn, max_eq_right (le_of_lt (lt_of_not_ge hsgn)),
        add_neg_cancel, mul_zero]
  have hN (t : ℝ) (h : 0 < t) (i : ι) : aN t i*aN t i = t*negativeWeights w i := by
    dsimp only [aN,negativeWeights]
    by_cases hsgn : 0 ≤ w i
    · simp only [uvP t i hsgn, max_eq_right (neg_nonpos.mpr hsgn), sub_self, mul_zero]
    · rw [uvN t i hsgn, max_eq_left (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hsgn))),
        ← pow_two, mul_pow, hadamardScale_sq, sub_neg_eq_add]
      have hu := huSq t h i
      rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hsgn))] at hu
      nlinarith [hu]
  obtain ⟨huExp, _⟩ := arrowhead_occupation_expansion α s b (fun i => |w i|) hs hb hbi hbs
    u htend htne (htpos.mono fun t hp i => huSq t hp i)
  obtain ⟨hvExp, _⟩ := arrowhead_occupation_expansion α s b (fun i => |w i|) hs hb hbi hbs
    v htend htne (htpos.mono fun t hp i => hvSq t hp i)
  obtain ⟨hPexp,hPhysP⟩ := arrowhead_occupation_expansion α s b (positiveWeights w) hs hb hbi hbs
    aP htend htne (htpos.mono fun t hp i => hP t hp i)
  obtain ⟨hNexp,hPhysN⟩ := arrowhead_occupation_expansion α s b (negativeWeights w) hs hb hbi hbs
    aN htend htne (htpos.mono fun t hp i => hN t hp i)
  let Q := ∑ i, ∑ j, w i*w j*dslope (centeredRealDifference α) (y i) (y j)
  have hSecond : 2*arrowheadTraceSecond s b g (fun i => |w i|) -
      arrowheadTraceSecond s b g (positiveWeights w) -
      arrowheadTraceSecond s b g (negativeWeights w) = Q :=
    arrowheadTraceSecond_renyi α hα y w hy hyn hylo hyhi
  have hDef (t : ℝ) : twoEndDeficit α s b (u t) (v t) =
      arrowheadEntropy α s b (u t) + arrowheadEntropy α s b (v t) -
      arrowheadEntropy α s b (aP t) - arrowheadEntropy α s b (aN t) := by
    unfold twoEndDeficit
    rw [symmetricSpectralSum_twoEndStar_full _ _ _ _ _ (fun i => 0 ≤ w i) (uvP t) (uvN t)]
    change _ - (arrowheadEntropy α s b (aP t) + arrowheadEntropy α s b (aN t) -
      ∑ i, occupationRenyi α (b i)) - _ = _
    ring
  have hRem : (fun t => twoEndDeficit α s b (u t) (v t) - t^2*Q) =o[l] (fun t => t^2) := by
    apply (((huExp.add hvExp).sub hPexp).sub hNexp).congr_left
    intro t
    simp only [hDef, ← hSecond]
    have hF := arrowheadFirst_signed s b w g
    dsimp only [g] at hF
    linear_combination -t*hF
  have ht2ne := htne.mono (fun _ h => pow_ne_zero 2 h)
  have hL := (isLittleO_iff_tendsto' (ht2ne.mono fun _ h hh => (h hh).elim)).mp hRem
  have hLim : Tendsto (fun t => twoEndDeficit α s b (u t) (v t)/t^2) l (𝓝 Q) := by
    have hSum : Tendsto (fun t => (twoEndDeficit α s b (u t) (v t) - t^2*Q)/t^2+Q) l (𝓝 Q) := by
      simpa only [zero_add] using hL.add (tendsto_const_nhds (x := Q))
    refine hSum.congr' ?_
    filter_upwards [htne] with t hn
    field_simp [hn]
    ring
  have hNeg : ∀ᶠ t in l, twoEndDeficit α s b (u t) (v t) < 0 := by
    have hNdiv : ∀ᶠ t in l, twoEndDeficit α s b (u t) (v t)/t^2 < 0 :=
      hLim (gt_mem_nhds hneg)
    filter_upwards [hNdiv,htpos] with t h ht'
    simpa only [zero_mul] using (div_lt_iff₀ (pow_pos ht' 2)).mp h
  obtain ⟨t,hnegT,hPP,hNN⟩ := (hNeg.and (hPhysP.and hPhysN)).exists
  refine ⟨u t,v t,hnegT,?_⟩
  let indicator (x : ℝ) : ℝ := if x ∈ Ioo 0 1 then 0 else 1
  have eP : symmetricSpectralSum indicator (arrowhead s b (aP t) (aP t))
      (arrowhead_transpose s b (aP t) (aP t)) = 0 := by
    unfold symmetricSpectralSum spectralSum
    exact Finset.sum_eq_zero (fun i _ => ite_eq_left (hPP i))
  have eN : symmetricSpectralSum indicator (arrowhead s b (aN t) (aN t))
      (arrowhead_transpose s b (aN t) (aN t)) = 0 := by
    unfold symmetricSpectralSum spectralSum
    exact Finset.sum_eq_zero (fun i _ => ite_eq_left (hNN i))
  have eb : ∑ i, indicator (b i) = 0 := Finset.sum_eq_zero (fun i _ => ite_eq_left (hb i))
  have eFull := symmetricSpectralSum_twoEndStar_full indicator s b (u t) (v t)
    (fun i => 0 ≤ w i) (uvP t) (uvN t)
  change _ = symmetricSpectralSum indicator (arrowhead s b (aP t) (aP t)) _ +
    symmetricSpectralSum indicator (arrowhead s b (aN t) (aN t)) _ - (∑ i, indicator (b i)) at eFull
  rw [eP,eN,eb,add_zero,sub_zero] at eFull
  intro k
  have hk := Finset.single_le_sum
    (f := fun i => indicator ((hermitian_of_real_symmetric (twoEndStar_transpose s b (u t) (v t))).eigenvalues i))
    (fun i _ => by unfold indicator; split <;> norm_num) (Finset.mem_univ k)
  change _ ≤ symmetricSpectralSum indicator (twoEndStar s b (u t) (v t))
    (twoEndStar_transpose s b (u t) (v t)) at hk
  rw [eFull] at hk
  by_contra hn
  dsimp only [indicator] at hk
  rw [ite_eq_right hn] at hk
  norm_num at hk

end FermionicRenyiAboveOne
