import Mathlib

open Matrix Filter Set
open scoped BigOperators Topology

namespace FerRenyiKernel

/-- Positivity on all finite lists, allowing repetitions. -/
def PositiveOn {X : Type*} (K : X → X → ℝ) (S : Set X) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ S) →
    (Matrix.of fun i j => K (x i) (x j)).PosSemidef

def CoefficientsPositive (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (Matrix.of fun (i j : Fin n) => C i.val j.val).PosSemidef

/-- Positive semidefiniteness passes through entrywise limits of finite Gram congruences. -/
theorem psd_of_congruence_limit {ι κ T : Type*} [Fintype ι] [Fintype κ]
    {l : Filter T} [l.NeBot] (A : T → Matrix ι ι ℝ) (W : T → Matrix κ ι ℝ)
    (B : Matrix κ κ ℝ) (hA : ∀ᶠ t in l, (A t).PosSemidef)
    (hlim : ∀ i j, Tendsto (fun t => (W t * A t * (W t)ᵀ) i j) l (𝓝 (B i j))) :
    B.PosSemidef := by
  have ht : Tendsto (fun t => W t * A t * (W t)ᵀ) l (𝓝 B) := by
    exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j => hlim i j)
  refine Matrix.posSemidef_is_closed.mem_of_tendsto ht ?_
  filter_upwards [hA] with t ht
  exact ht.mul_mul_conjTranspose_same (W t)

/-- Once local series positivity is equivalent to kernel positivity in a neighborhood,
continuity of the series coefficients propagates it throughout a connected domain. -/
theorem locally_positive_everywhere {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (K : X → X → ℝ) (C : X → ℕ → ℕ → ℝ)
    (hC : ∀ p q, Continuous (fun x => C x p q))
    (hlocal : ∀ x, CoefficientsPositive (C x) ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ PositiveOn K U)
    (hseed : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ PositiveOn K U) :
    ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ PositiveOn K U := by
  let good : Set X := {x | CoefficientsPositive (C x)}
  have hclosed : IsClosed good := by
    have heq : good = ⋂ n : ℕ, {x | (Matrix.of fun (i j : Fin n) => C x i.val j.val).PosSemidef} := by
      ext x
      simp [good, CoefficientsPositive]
    rw [heq]
    refine isClosed_iInter (fun n => ?_)
    apply Matrix.posSemidef_is_closed.preimage
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact hC i.val j.val
  have hopen : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hK⟩ := (hlocal x).mp hx
    refine Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => ?_
    exact (hlocal y).mpr ⟨U, hU, hy, hK⟩
  have hn : good.Nonempty := by
    obtain ⟨U, hU, ⟨x, hx⟩, hK⟩ := hseed
    exact ⟨x, (hlocal x).mpr ⟨U, hU, hx, hK⟩⟩
  have hall : good = univ := (show IsClopen good from ⟨hclosed, hopen⟩).eq_univ hn
  intro x
  apply (hlocal x).mp
  have hx : x ∈ good := by rw [hall]; exact mem_univ x
  exact hx

/-- The diagonal is nonnegative whenever the kernel is positive locally. -/
theorem diagonal_nonneg_of_positiveOn {X : Type*} {K : X → X → ℝ} {S : Set X}
    (hK : PositiveOn K S) {x : X} (hx : x ∈ S) :
    0 ≤ K x x := by
  exact (hK 1 (fun _ => x) (fun _ => hx)).diag_nonneg (i := 0)


def differenceWeight (p j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (p - j) * (p.choose j : ℝ)

private theorem differenceWeight_sum_pow (p q : ℕ) :
    (∑ j ∈ Finset.range (p + 1), differenceWeight p j * (j : ℝ) ^ q) =
      (fwdDiff (1 : ℝ))^[p] (fun x : ℝ => x ^ q) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [differenceWeight, zsmul_eq_mul, nsmul_eq_mul]

/-- The monomial of degree below the order is annihilated by forward differences. -/
theorem differenceWeight_sum_pow_zero {p q : ℕ} (h : q < p) :
    (∑ j ∈ Finset.range (p + 1), differenceWeight p j * (j : ℝ) ^ q) = 0 := by
  rw [differenceWeight_sum_pow, fwdDiff_iter_pow_eq_zero_of_lt h, Pi.zero_apply]

/-- The monomial with degree equal to the order gives its factorial. -/
theorem differenceWeight_sum_pow_factorial (p : ℕ) :
    (∑ j ∈ Finset.range (p + 1), differenceWeight p j * (j : ℝ) ^ p) =
      (p.factorial : ℝ) := by
  rw [differenceWeight_sum_pow, fwdDiff_iter_eq_factorial]
  rfl

def samplingMatrix (K : ℝ → ℝ → ℝ) (c t : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => K (c + (i.val : ℝ) * t) (c + (j.val : ℝ) * t)

noncomputable def differenceMatrix (t : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => differenceWeight i.val j.val / ((i.val.factorial : ℝ) * t ^ i.val)

/-- Positivity is inherited by the coefficient matrices through the normalized grid limits. -/
theorem coefficientsPositive_of_difference_limits (K : ℝ → ℝ → ℝ)
    (c : ℝ) (S : Set ℝ) (hS : S ∈ 𝓝 c) (hK : PositiveOn K S) (C : ℕ → ℕ → ℝ)
    (hlim : ∀ (n : ℕ) (i j : Fin n),
      Tendsto (fun t => (differenceMatrix t n * samplingMatrix K c t n *
        (differenceMatrix t n)ᵀ) i j) (𝓝[≠] 0) (𝓝 (C i.val j.val))) :
    CoefficientsPositive C := by
  intro n
  refine psd_of_congruence_limit (samplingMatrix K c · n) (differenceMatrix · n)
    (Matrix.of fun i j => C i.val j.val) ?_ (hlim n)
  have ht (i : Fin n) : ∀ᶠ t : ℝ in 𝓝[≠] 0, c + (i.val : ℝ) * t ∈ S := by
    have hc : Continuous (fun t : ℝ => c + (i.val : ℝ) * t) := by fun_prop
    have hu : Tendsto (fun t : ℝ => c + (i.val : ℝ) * t) (𝓝[≠] 0) (𝓝 c) := by
      simpa using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds : (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0)
    apply hu.eventually
    simpa using hS
  filter_upwards [(Filter.eventually_all).mpr ht] with t ht
  exact hK n (fun i => c + (i.val : ℝ) * t) ht

/-- Positivity of the Taylor coefficient matrices gives positivity at each point where the
rectangular partial sums recover the kernel entries. -/
theorem positiveOn_of_coefficient_limits (K : ℝ → ℝ → ℝ) (c : ℝ) (S : Set ℝ)
    (C : ℕ → ℕ → ℝ) (hC : CoefficientsPositive C)
    (hlim : ∀ x ∈ S, ∀ y ∈ S, Tendsto
      (fun n : ℕ => ∑ p : Fin n, ∑ q : Fin n, (x - c) ^ p.val * C p.val q.val * (y - c) ^ q.val)
      atTop (𝓝 (K x y))) :
    PositiveOn K S := by
  intro n x hx
  let A (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ p : Fin m, ∑ q : Fin m,
      (x i - c) ^ p.val * C p.val q.val * (x j - c) ^ q.val
  have hA (m : ℕ) : (A m).PosSemidef := by
    let V : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i p => (x i - c) ^ p.val
    have h : A m = V * (Matrix.of fun (p q : Fin m) => C p.val q.val) * Vᵀ := by
      ext i j
      simp only [A, V, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h]
    exact (hC m).mul_mul_conjTranspose_same V
  have hT : Tendsto A atTop (𝓝 (Matrix.of fun i j => K (x i) (x j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim (x i) (hx i) (x j) (hx j)
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hT (Eventually.of_forall hA)

end FerRenyiKernel
