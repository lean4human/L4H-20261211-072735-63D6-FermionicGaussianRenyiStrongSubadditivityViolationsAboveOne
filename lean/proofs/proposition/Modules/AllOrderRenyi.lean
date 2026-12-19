import RenyiTwoEndViolation
import TwoEndOccupationPartitions

open Set

namespace FermionicRenyiAboveOne

/-- Every Rényi order above one admits a finite fermionic Gaussian
    violation of strong subadditivity. -/
theorem all_order_renyi_violation (α : ℝ) (hα : 1 < α) : ViolatesAt α := by
  obtain ⟨n,y,w,hy,hyBound,hneg⟩ := centeredRenyi_quad_negative α hα (1/4) (by norm_num)
  have hn : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    subst n
    simp at hneg
  have hylo (i : Fin n) : -1/2 < y i := by linarith [(abs_lt.mp (hyBound i).2).1]
  have hyhi (i : Fin n) : y i < 1/2 := by linarith [(abs_lt.mp (hyBound i).2).2]
  obtain ⟨u,v,hgap,hphys⟩ := renyi_twoEnd_violation_of_witness α hα y w hy
    (fun i => (hyBound i).1) hylo hyhi hneg
  exact violatesAt_of_twoEndStar α (1/2) hn (fun i => 1/2+y i) u v
    (fun i => ⟨(hphys i).1.le, (hphys i).2.le⟩) hgap

end FermionicRenyiAboveOne
