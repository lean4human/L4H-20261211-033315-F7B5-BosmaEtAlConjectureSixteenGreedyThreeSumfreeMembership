import Target
import SumfreePeriod

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ g : ℕ, 2 ≤ g →
    (∀ z : ℕ, 0 < z →
      ((∃ n : ℕ, z ∈ SumfreePrefix.greedyPrefix g n) ↔ SumfreeCandidate.mem g z)) ∧
    (∀ n : ℕ, g + 1 < n →
      SumfreePrefix.head g (n + (2 * g + 1)) % SumfreeCandidate.modulus g =
        SumfreePrefix.head g n % SumfreeCandidate.modulus g)
  intro g hg
  exact ⟨fun _ _ => SumfreePrefix.range_iff hg, fun _ => SumfreePeriod.periodic hg⟩
