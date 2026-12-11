-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Recurrence.MetaFibonacci.SobolewskiUlasParityPositions

open D5.S1.Recurrence.MetaFibonacci.SobolewskiUlasParityPositions (h)

private theorem recurrence_agrees : wishpool_target_prop.h = h := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp only [wishpool_target_prop.h, h]
    · simp only [wishpool_target_prop.h, h]
    · have hPrevious : wishpool_target_prop.h (n + 1) = h (n + 1) :=
        ih (n + 1) (by omega)
      have hNested : min (n + 2 - h (n + 1)) (n + 1) < n + 2 :=
        lt_of_le_of_lt (min_le_right _ _) (by omega)
      rw [wishpool_target_prop.h, h, hPrevious, ih _ hNested, ih n (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [recurrence_agrees]
  exact D5.S1.Recurrence.MetaFibonacci.SobolewskiUlasParityPositions.result
