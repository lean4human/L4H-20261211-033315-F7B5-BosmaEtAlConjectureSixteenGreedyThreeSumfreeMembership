import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let greedyPrefix (g : Nat) : Nat → List Nat :=
      Nat.rec [g + 1, g, 1] fun _ s =>
        have hnext :
            ∃ n : Nat, s.headD 0 < n ∧
              ¬ (∃ x ∈ s, ∃ y ∈ s, ∃ w ∈ s, x < y ∧ y < w ∧ x + y + w = n) := by
          refine ⟨3 * s.sum + s.headD 0 + 1, by omega, ?_⟩
          rintro ⟨x, hx, y, hy, w, hw, _, _, hsum⟩
          have hx_le := List.le_sum_of_mem hx
          have hy_le := List.le_sum_of_mem hy
          have hw_le := List.le_sum_of_mem hw
          omega
        Nat.find hnext :: s
    ∀ g : Nat, 2 ≤ g →
      let m := 10 * g + 3
      (∀ z : Nat, 0 < z →
        ((∃ n : Nat, z ∈ greedyPrefix g n) ↔
          z = 1 ∨ z = 2 * g + 1 ∨ z = 6 * g + 1 ∨
          (g ≤ z % m ∧ z % m ≤ 2 * g) ∨
          (6 * g + 2 ≤ z % m ∧ z % m ≤ 7 * g + 1))) ∧
      (∀ n : Nat, g + 1 < n →
        (greedyPrefix g (n + (2 * g + 1))).headD 0 % m =
          (greedyPrefix g n).headD 0 % m)
