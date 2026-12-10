import Mathlib

def wishpool_target_prop : Prop :=
  let r : ℕ → ℕ := fun n => h n % 2
  let u : ℕ → ℕ → ℕ := fun i => Nat.nth (fun m => r m = i)
  ∀ i : ℕ, i < 2 →
    ∃ k : ℕ, 2 ≤ k ∧
      (Submodule.span ℤ {f : ℕ → ℤ | ∃ j a : ℕ,
        a < k ^ j ∧ f = fun n => (u i (k ^ j * n + a) : ℤ)}).FG
where
  h : ℕ → ℕ
    | 0 => 1
    | 1 => 1
    | n + 2 => h (min (n + 2 - h (n + 1)) (n + 1)) + h n
  termination_by n => n
  decreasing_by all_goals omega
