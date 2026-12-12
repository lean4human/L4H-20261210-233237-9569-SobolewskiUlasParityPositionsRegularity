-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Recurrence.MetaFibonacci.SobolewskiUlasParityPositions

open D5.S1.Recurrence.MetaFibonacci.SobolewskiUlasParityPositions

private theorem recurrence_agrees : wishpool_target_prop.h = h := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      exact wishpool_target_prop.h.eq_1.trans h.eq_1.symm
    | succ n =>
      cases n with
      | zero =>
        exact wishpool_target_prop.h.eq_2.trans h.eq_2.symm
      | succ n =>
        change wishpool_target_prop.h (n + 2) = h (n + 2)
        have hPrevious : wishpool_target_prop.h (n + 1) = h (n + 1) :=
          ih (n + 1) (by omega)
        have hNested : min (n + 2 - h (n + 1)) (n + 1) < n + 2 :=
          lt_of_le_of_lt (min_le_right _ _) (by omega)
        calc
          wishpool_target_prop.h (n + 2) =
              wishpool_target_prop.h (min (n + 2 - wishpool_target_prop.h (n + 1)) (n + 1)) +
                wishpool_target_prop.h n := wishpool_target_prop.h.eq_3 n
          _ = h (min (n + 2 - h (n + 1)) (n + 1)) + h n := by
            rw [hPrevious, ih _ hNested, ih n (by omega)]
          _ = h (n + 2) := (h.eq_3 n).symm

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [recurrence_agrees]
  exact D5.S1.Recurrence.MetaFibonacci.SobolewskiUlasParityPositions.result
