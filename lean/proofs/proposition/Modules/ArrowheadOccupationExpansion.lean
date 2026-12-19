import ArrowheadRootTaylor
import SimpleDiagonalRoots
import ArrowheadDirectSum
import RenyiArrowheadCoefficient
import RenyiOccupationTaylor
import RealArrowheadSpectrum

open Set Filter Asymptotics Matrix
open scoped Topology

namespace FermionicRenyiAboveOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def arrowheadEntropy (α s : ℝ) (b a : ι → ℝ) : ℝ :=
  symmetricSpectralSum (occupationRenyi α) (arrowhead s b a a) (arrowhead_transpose s b a a)

noncomputable def arrowheadTraceFirst (s : ℝ) (b : ι → ℝ) (g : ℝ → ℝ) (p : ι → ℝ) : ℝ :=
  g s * (∑ i, p i / (s-b i)) + ∑ i, g (b i) * (p i/(b i-s))

/-- The spectral entropy expansion of a finite symmetric arrowhead at its
    distinct unperturbed levels. Its perturbed spectrum also stays physical. -/
theorem arrowhead_occupation_expansion (α s : ℝ) (b p : ι → ℝ)
    (hs : s ∈ Set.Ioo 0 1) (hb : ∀ i, b i ∈ Set.Ioo 0 1)
    (hi : Function.Injective b) (hne : ∀ i, s ≠ b i)
    (a : ℝ → ι → ℝ) {l : Filter ℝ}
    (htend : Tendsto (fun t : ℝ => t) l (𝓝 0)) (ht : ∀ᶠ t in l, t ≠ 0)
    (ha : ∀ᶠ t in l, ∀ i, a t i*a t i = t*p i) :
    ((fun t => arrowheadEntropy α s b (a t) - (occupationRenyi α s + ∑ i, occupationRenyi α (b i)) -
      t*arrowheadTraceFirst s b (binaryRenyiDerivative α) p -
      t^2*arrowheadTraceSecond s b (binaryRenyiDerivative α) p) =o[l] (fun t => t^2)) ∧
    (∀ᶠ t in l, ∀ i, (hermitian_of_real_symmetric
      (arrowhead_transpose s b (a t) (a t))).eigenvalues i ∈ Set.Ioo 0 1) := by
  obtain ⟨r,h₀,hper,hfac⟩ := arrowhead_simple_root_matching s b p hi hne a a htend ha
  have hroot (j : Unit ⊕ ι) : ∀ᶠ t in l, (arrowhead s b (a t) (a t)).charpoly.eval (r t j) = 0 := by
    filter_upwards [hfac] with t h
    rw [h.2, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  let f := occupationRenyi α
  let g := binaryRenyiDerivative α
  let L := ∑ i, p i / (s-b i)
  let Q := L * ∑ i, -p i / (s-b i)^2
  let Li (i : ι) := p i/(b i-s)
  let Qi (i : ι) := p i * ((∑ j ∈ Finset.univ.erase i, p j/(b i-b j)) - Li i)/(b i-s)^2
  have hrootC := arrowhead_center_root_taylor s b p hne a a h₀ ht ha (hroot (.inl ()))
  have hrootP (i : ι) :=
    arrowhead_peripheral_root_taylor s b p i (Ne.symm (hne i))
      (fun j hj => fun h => hj (hi h.symm)) a a htend (hper i) ht ha (hroot (.inr i))
  have hC := occupationRenyi_comp_root α s L Q hs.1 hs.2 h₀ ht hrootC.1 hrootC.2
  have hP (i : ι) := occupationRenyi_comp_root α (b i) (Li i) (Qi i)
    (hb i).1 (hb i).2 (hper i) ht (hrootP i).1 (hrootP i).2
  have hSum (i : ι) :
      (fun t => f (r t (.inr i)) - f (b i) - t*(Li i*g (b i)) -
        t^2*(Qi i*g (b i) + (Li i)^2 * (deriv g (b i)/2))) =o[l] (fun t => t^2) := hP i
  have hPs := Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset ι))
    (fun i _ => hSum i)
  have hAll := hC.add hPs
  have hSpectral : ∀ᶠ t in l, arrowheadEntropy α s b (a t) = f (r t (.inl ())) +
      ∑ i, f (r t (.inr i)) := by
    filter_upwards [hfac] with t h
    unfold arrowheadEntropy symmetricSpectralSum
    rw [spectralSum_of_real_charpoly (arrowhead_transpose s b (a t) (a t)) _ h.2,
      Fintype.sum_sum_type]
    simp [f]
  have hFirst : arrowheadTraceFirst s b g p = L*g s + ∑ i, Li i*g (b i) := by
    unfold arrowheadTraceFirst
    rw [mul_comm (g s)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hSecond : arrowheadTraceSecond s b g p = Q*g s + L^2*(deriv g s/2) +
      ∑ i, (Qi i*g (b i) + (Li i)^2*(deriv g (b i)/2)) := by
    unfold arrowheadTraceSecond
    change g s*Q + deriv g s/2*L^2 + (∑ i, (g (b i)*Qi i + deriv g (b i)/2*(Li i)^2)) = _
    rw [mul_comm (g s) Q, mul_comm (deriv g s/2) (L^2)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · apply hAll.congr'
    · filter_upwards [hSpectral] with t he
      simp only [Finset.sum_apply]
      change f (r t (.inl ())) - f s - t*(L*g s) - t^2*(Q*g s+L^2*(deriv g s/2)) +
          (∑ i, (f (r t (.inr i)) - f (b i) - t*(Li i*g (b i)) -
            t^2*(Qi i*g (b i) + (Li i)^2*(deriv g (b i)/2)))) =
        arrowheadEntropy α s b (a t) - (f s + ∑ i, f (b i)) -
          t*arrowheadTraceFirst s b g p - t^2*arrowheadTraceSecond s b g p
      simp only [he, hFirst, hSecond, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    · exact EventuallyEq.rfl
  · have hu : ∀ᶠ t in l, ∀ j : Unit ⊕ ι, r t j ∈ Set.Ioo 0 1 := by
      apply eventually_all.mpr
      rintro (⟨⟩ | i)
      · exact h₀ (Ioo_mem_nhds hs.1 hs.2)
      · exact hper i (Ioo_mem_nhds (hb i).1 (hb i).2)
    filter_upwards [hfac,hu] with t h hphys i
    obtain ⟨j,hj⟩ := eigenvalues_of_real_charpoly_mem
      (arrowhead_transpose s b (a t) (a t)) (r t) h.2 i
    rw [hj]
    exact hphys j

end FermionicRenyiAboveOne
