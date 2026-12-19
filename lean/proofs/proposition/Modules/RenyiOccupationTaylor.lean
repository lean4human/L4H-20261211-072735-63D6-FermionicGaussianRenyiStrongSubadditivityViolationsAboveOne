import BinaryRenyiDerivative
import Mathlib.Analysis.Calculus.Taylor

open Set Filter Asymptotics
open scoped Topology

namespace FermionicRenyiAboveOne

theorem occupationRenyi_contDiffAt (α x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ContDiffAt ℝ 2 (occupationRenyi α) x := by
  have hp : ContDiffAt ℝ 2 (fun u : ℝ => u^α) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  have hm : ContDiffAt ℝ 2 (fun u : ℝ => (1-u)^α) x :=
    (Real.contDiffAt_rpow_const_of_ne (p := α) (sub_pos.mpr hx').ne').comp x (by fun_prop)
  have hpos : 0 < x^α + (1-x)^α :=
    add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (sub_pos.mpr hx') _)
  exact ((hp.add hm).log hpos.ne').div_const _

theorem occupationRenyi_localDeriv (α x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    deriv (occupationRenyi α) =ᶠ[𝓝 x] binaryRenyiDerivative α := by
  filter_upwards [Ioo_mem_nhds hx hx'] with y hy
  exact (binaryRenyi_hasDerivAt α y hy.1 hy.2).deriv

theorem occupationRenyi_taylor (α x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    (fun y => occupationRenyi α y - occupationRenyi α x -
        (y-x)*binaryRenyiDerivative α x -
        (y-x)^2 * (deriv (binaryRenyiDerivative α) x / 2))
      =o[𝓝 x] (fun y => (y-x)^2) := by
  have hS : ContDiffOn ℝ 2 (occupationRenyi α) (Ioo 0 1) := fun y hy =>
    (occupationRenyi_contDiffAt α y hy.1 hy.2).contDiffWithinAt
  have ht := taylor_isLittleO (n := 2) (convex_Ioo (0 : ℝ) 1) (show x ∈ Ioo 0 1 from ⟨hx,hx'⟩) hS
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hx hx')] at ht
  refine ht.congr_left ?_
  intro y
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_of_isOpen isOpen_Ioo ⟨hx,hx'⟩,
    iteratedDerivWithin_of_isOpen isOpen_Ioo ⟨hx,hx'⟩]
  have hg := (binaryRenyi_hasDerivAt α x hx hx').deriv
  have hgg := (occupationRenyi_localDeriv α x hx hx').deriv_eq
  rw [show iteratedDeriv 2 (occupationRenyi α) = deriv (deriv (occupationRenyi α)) by
    rw [show (2 : ℕ) = 1+1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]]
  rw [iteratedDeriv_one, hg, hgg]
  norm_num [smul_eq_mul]
  ring

/-- Substituting a second-order spectral branch into the entropy keeps the
    explicit first two coefficients and a little-o remainder. -/
theorem occupationRenyi_comp_root (α x L Q : ℝ) (hx : 0 < x) (hx' : x < 1)
    {l : Filter ℝ} {r : ℝ → ℝ}
    (hr : Tendsto r l (𝓝 x)) (ht : ∀ᶠ t in l, t ≠ 0)
    (h₁ : Tendsto (fun t => (r t-x)/t) l (𝓝 L))
    (h₂ : (fun t => r t-x-t*L-t^2*Q) =o[l] (fun t => t^2)) :
    (fun t => occupationRenyi α (r t) - occupationRenyi α x -
      t*(L*binaryRenyiDerivative α x) -
      t^2*(Q*binaryRenyiDerivative α x+L^2*(deriv (binaryRenyiDerivative α) x/2)))
      =o[l] (fun t => t^2) := by
  let g := binaryRenyiDerivative α x
  let d := deriv (binaryRenyiDerivative α) x / 2
  let f := occupationRenyi α
  let R := fun y => f y - f x - (y-x)*g - (y-x)^2*d
  have hR : R =o[𝓝 x] (fun y => (y-x)^2) := occupationRenyi_taylor α x hx hx'
  have hRlim : Tendsto (fun y => R y/(y-x)^2) (𝓝 x) (𝓝 0) :=
    (isLittleO_iff_tendsto (fun y hy => by
      have h : y=x := by
        by_contra hn
        exact pow_ne_zero 2 (sub_ne_zero.mpr hn) hy
      subst y
      simp [R])).mp hR
  have hR' : Tendsto (fun t => R (r t)/t^2) l (𝓝 0) := by
    have hprod := (hRlim.comp hr).mul (h₁.pow 2)
    have hprod' : Tendsto (fun t => R (r t)/(r t-x)^2 * ((r t-x)/t)^2) l (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using hprod
    refine hprod'.congr' ?_
    filter_upwards [ht] with t htn
    by_cases he : r t = x
    · simp [he,R]
    · field_simp [htn, sub_ne_zero.mpr he]
  have hsq : Tendsto (fun t => ((r t-x)^2-t^2*L^2)/t^2) l (𝓝 0) := by
    have hq := (h₁.pow 2).sub (tendsto_const_nhds (x := L^2))
    simp only [sub_self] at hq
    refine hq.congr' ?_
    filter_upwards [ht] with t htn
    field_simp [htn]
  have hne : ∀ᶠ t in l, t^2 ≠ 0 := ht.mono (fun _ h => pow_ne_zero _ h)
  have ho₂ := (isLittleO_iff_tendsto' (hne.mono fun _ h hz => (h hz).elim)).mp h₂
  have H := hR'.add ((ho₂.mul (tendsto_const_nhds (x := g))).add (hsq.mul (tendsto_const_nhds (x := d))))
  apply isLittleO_of_tendsto' (hne.mono fun _ h hz => (h hz).elim)
  simp only [zero_mul, add_zero] at H
  refine H.congr' ?_
  filter_upwards [ht] with t htn
  change R (r t)/t^2 + ((r t-x-t*L-t^2*Q)/t^2*g + ((r t-x)^2-t^2*L^2)/t^2*d) =
      (f (r t)-f x-t*(L*g)-t^2*(Q*g+L^2*d))/t^2
  dsimp only [R]
  field_simp [htn]
  ring

end FermionicRenyiAboveOne
