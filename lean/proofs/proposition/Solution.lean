import Target
import AllOrderRenyi

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ α : ℝ, 1 < α → FermionicRenyiAboveOne.ViolatesAt α
  exact FermionicRenyiAboveOne.all_order_renyi_violation
