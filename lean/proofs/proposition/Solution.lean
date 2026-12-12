-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Words.Complexity.ThueMorseReducedAbelianEven

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  exact D5.S1.Words.Complexity.reducedAbelianComplexity_even_difference n hn
