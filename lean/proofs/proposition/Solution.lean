import Target
import Trine

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  obtain ⟨R,hr,hm,he⟩ := Tri.witness k hk
  refine ⟨R,⟨hr,hm⟩,?_⟩
  intro A ha S hs
  exact div_le_div_of_nonneg_right (he A ha S hs.1 hs.2) (by norm_num : (0:ℝ) ≤ 3)
