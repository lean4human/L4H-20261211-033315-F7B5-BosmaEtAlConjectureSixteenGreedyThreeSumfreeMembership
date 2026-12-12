import SumfreeCandidate

open SumfreeCandidate

abbrev SumfreePrefix.forbidden (s : List ℕ) (z : ℕ) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c ∧ a + b + c = z

private theorem SumfreePrefix.exists_next (s : List ℕ) :
    ∃ z, s.headD 0 < z ∧ ¬ forbidden s z := by
  refine ⟨3 * s.sum + s.headD 0 + 1, by omega, ?_⟩
  rintro ⟨a, ha, b, hb, c, hc, _, _, hsum⟩
  have := List.le_sum_of_mem ha
  have := List.le_sum_of_mem hb
  have := List.le_sum_of_mem hc
  omega

noncomputable def SumfreePrefix.next (s : List ℕ) : ℕ := by
  classical
  exact Nat.find (exists_next s)

noncomputable def SumfreePrefix.greedyPrefix (g : ℕ) : ℕ → List ℕ :=
  Nat.rec [g + 1, g, 1] fun _ s => next s :: s

noncomputable def SumfreePrefix.head (g n : ℕ) : ℕ := (greedyPrefix g n).headD 0

theorem SumfreePrefix.invariant {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    g + 1 + n ≤ head g n ∧
      ∀ z, z ∈ greedyPrefix g n ↔ z ≤ head g n ∧ mem g z := by
  induction n with
  | zero =>
    have hhead : head g 0 = g + 1 := rfl
    rw [hhead]
    refine ⟨by omega, ?_⟩
    intro z
    change z ∈ [g + 1, g, 1] ↔ z ≤ g + 1 ∧ mem g z
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hz
      have hz' : z ≤ g + 1 := by omega
      rw [small (by unfold modulus; omega)]
      omega
    · rintro ⟨hz, hmem⟩
      rw [small (by unfold modulus; omega)] at hmem
      omega
  | succ n ih =>
    classical
    let s := greedyPrefix g n
    let x := next s
    change g + 1 + n ≤ s.headD 0 ∧ (∀ z, z ∈ s ↔ z ≤ s.headD 0 ∧ mem g z) at ih
    have hx : s.headD 0 < x ∧ ¬ forbidden s x := Nat.find_spec (exists_next s)
    have hgap {z : ℕ} (hz : s.headD 0 < z) (hzx : z < x) : ¬ mem g z := by
      have hmin := Nat.find_min (exists_next s) (show z < Nat.find (exists_next s) from hzx)
      have hforb : forbidden s z := by by_contra h; exact hmin ⟨hz, h⟩
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hsum⟩ := hforb
      exact excludes hg ⟨a, b, c, hab, hbc, ((ih.2 a).mp ha).2,
        ((ih.2 b).mp hb).2, ((ih.2 c).mp hc).2, hsum⟩
    have hmemx : mem g x := by
      by_contra h
      obtain ⟨a, b, c, hab, hbc, ha, hb, hc, hsum⟩ := cover hg (by omega) h
      have ha' := positive hg ha
      have hbound {z : ℕ} (hz : z < x) (hmem : mem g z) : z ∈ s := by
        apply (ih.2 z).mpr
        exact ⟨le_of_not_gt (fun hlt => hgap hlt hz hmem), hmem⟩
      exact hx.2 ⟨a, hbound (by omega) ha, b, hbound (by omega) hb,
        c, hbound (by omega) hc, hab, hbc, hsum⟩
    change g + 1 + (n + 1) ≤ x ∧ (∀ z, z ∈ x :: s ↔ z ≤ x ∧ mem g z)
    refine ⟨by omega, ?_⟩
    intro z
    rw [List.mem_cons]
    constructor
    · rintro (rfl | hz)
      · exact ⟨le_rfl, hmemx⟩
      · obtain ⟨hle, hm⟩ := (ih.2 z).mp hz
        exact ⟨by omega, hm⟩
    · rintro ⟨hle, hm⟩
      by_cases he : z = x
      · exact Or.inl he
      · exact Or.inr ((ih.2 z).mpr ⟨by by_contra h; exact hgap (by omega) (by omega) hm, hm⟩)

theorem SumfreePrefix.range_iff {g z : ℕ} (hg : 2 ≤ g) :
    (∃ n : ℕ, z ∈ greedyPrefix g n) ↔ mem g z := by
  constructor
  · rintro ⟨n, hz⟩
    exact ((invariant hg n).2 z |>.mp hz).2
  · intro hz
    exact ⟨z, ((invariant hg z).2 z).mpr ⟨by have := (invariant hg z).1; omega, hz⟩⟩

theorem SumfreePrefix.is_next {g n : ℕ} (hg : 2 ≤ g) :
    head g n < head g (n + 1) ∧ mem g (head g (n + 1)) ∧
      ∀ z, head g n < z → z < head g (n + 1) → ¬ mem g z := by
  classical
  let s := greedyPrefix g n
  let x := next s
  change s.headD 0 < x ∧ mem g x ∧ ∀ z, s.headD 0 < z → z < x → ¬ mem g z
  have hx : s.headD 0 < x ∧ ¬ forbidden s x := Nat.find_spec (exists_next s)
  have hmemx : mem g x := ((invariant hg (n + 1)).2 x |>.mp (List.mem_cons_self)).2
  refine ⟨hx.1, hmemx, ?_⟩
  intro z hz hzx hmem
  have hpre : z ∈ x :: s := ((invariant hg (n + 1)).2 z).mpr ⟨by exact hzx.le, hmem⟩
  rcases List.mem_cons.mp hpre with h | h
  · omega
  · have hle := ((invariant hg n).2 z |>.mp h).1
    exact (Nat.not_le.mpr hz) hle

theorem SumfreePrefix.unique_next {g n z : ℕ} (hg : 2 ≤ g) (hlt : head g n < z)
    (hz : mem g z) (hgap : ∀ x, head g n < x → x < z → ¬ mem g x) :
    head g (n + 1) = z := by
  obtain ⟨hn, hmem, hmin⟩ := is_next (n := n) hg
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hgap _ hn h hmem
  · exact hmin _ hlt h hz
