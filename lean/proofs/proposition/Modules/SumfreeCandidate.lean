import Mathlib

def SumfreeCandidate.modulus (g : ℕ) : ℕ := 10 * g + 3

def SumfreeCandidate.low (g z : ℕ) : Prop := g ≤ z ∧ z ≤ 2 * g

def SumfreeCandidate.high (g z : ℕ) : Prop := 6 * g + 2 ≤ z ∧ z ≤ 7 * g + 1

def SumfreeCandidate.mem (g z : ℕ) : Prop :=
  z = 1 ∨ z = 2 * g + 1 ∨ z = 6 * g + 1 ∨
    low g (z % modulus g) ∨ high g (z % modulus g)

def SumfreeCandidate.triple (g z : ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ mem g a ∧ mem g b ∧ mem g c ∧ a + b + c = z

theorem SumfreeCandidate.small {g z : ℕ} (hz : z < modulus g) :
    mem g z ↔ z = 1 ∨ (g ≤ z ∧ z ≤ 2 * g + 1) ∨ (6 * g + 1 ≤ z ∧ z ≤ 7 * g + 1) := by
  rw [mem, Nat.mod_eq_of_lt hz]
  unfold low high
  omega

theorem SumfreeCandidate.positive {g z : ℕ} (hg : 2 ≤ g) (hz : mem g z) : 0 < z := by
  by_contra h
  have hz0 : z = 0 := by omega
  subst z
  unfold mem low high at hz
  rw [Nat.zero_mod] at hz
  omega

private theorem SumfreeCandidate.low_shift {g z q : ℕ} (hz : low g z) :
    mem g (q * modulus g + z) := by
  have hr : z < modulus g := by unfold modulus low at *; omega
  exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [Nat.mod_eq_of_lt hr] using hz))))

private theorem SumfreeCandidate.high_shift {g z q : ℕ} (hz : high g z) :
    mem g (q * modulus g + z) := by
  unfold high at hz
  have hr : z < modulus g := by unfold modulus; omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [high, Nat.mod_eq_of_lt hr] using hz))))

private theorem SumfreeCandidate.one {g : ℕ} : mem g 1 := Or.inl rfl

private theorem SumfreeCandidate.initialLow {g z : ℕ} (hz₁ : g ≤ z) (hz₂ : z ≤ 2 * g + 1) :
    mem g z :=
  (small (by unfold modulus; omega)).mpr (Or.inr (Or.inl ⟨hz₁, hz₂⟩))

private theorem SumfreeCandidate.initialHigh {g z : ℕ}
    (hz₁ : 6 * g + 1 ≤ z) (hz₂ : z ≤ 7 * g + 1) :
    mem g z :=
  (small (by unfold modulus; omega)).mpr (Or.inr (Or.inr ⟨hz₁, hz₂⟩))

private theorem SumfreeCandidate.split_sum {a b c d s : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (hlo : a + c ≤ s) (hhi : s ≤ b + d) :
    ∃ x y : ℕ, a ≤ x ∧ x ≤ b ∧ c ≤ y ∧ y ≤ d ∧ x + y = s := by
  let x := max a (s - d)
  refine ⟨x, s - x, ?_⟩
  dsimp [x]
  omega

private theorem SumfreeCandidate.distinct_pair_sum {a b s : ℕ}
    (hlo : 2 * a + 1 ≤ s) (hhi : s + 1 ≤ 2 * b) :
    ∃ x y : ℕ, a ≤ x ∧ x < y ∧ y ≤ b ∧ x + y = s := by
  let x := max a (s - b)
  refine ⟨x, s - x, ?_⟩
  dsimp [x]
  omega

private theorem SumfreeCandidate.distinct_triple_sum {a b s : ℕ}
    (hlo : 3 * a + 3 ≤ s) (hhi : s + 3 ≤ 3 * b) :
    ∃ x y z : ℕ, a ≤ x ∧ x < y ∧ y < z ∧ z ≤ b ∧ x + y + z = s := by
  let x := max a (s - (2 * b - 1))
  have hmin : 2 * (x + 1) + 1 ≤ s - x := by dsimp [x]; omega
  have hmax : s - x + 1 ≤ 2 * b := by dsimp [x]; omega
  obtain ⟨y, z, hy, hyz, hz, hsum⟩ := distinct_pair_sum hmin hmax
  exact ⟨x, y, z, le_max_left _ _, by omega, hyz, hz, by omega⟩

private theorem SumfreeCandidate.initial_gap {g z : ℕ} (hg : 2 ≤ g)
    (hz : 2 * g + 2 ≤ z) (hz' : z ≤ 6 * g) : triple g z := by
  by_cases h : z ≤ 4 * g + 2
  · obtain ⟨x, y, hx, hxy, hy, hs⟩ :=
      distinct_pair_sum (a := g) (b := 2 * g + 1) (s := z - 1) (by omega) (by omega)
    exact ⟨1, x, y, by omega, hxy, one, initialLow hx (by omega), initialLow (by omega) hy, by omega⟩
  · obtain ⟨x, y, w, hx, hxy, hyw, hw, hs⟩ :=
      distinct_triple_sum (a := g) (b := 2 * g + 1) (s := z) (by omega) (by omega)
    exact ⟨x, y, w, hxy, hyw, initialLow hx (by omega),
      initialLow (by omega) (by omega), initialLow (by omega) hw, hs⟩

private theorem SumfreeCandidate.low_gap {g q r : ℕ} (hg : 2 ≤ g) (hq : 0 < q)
    (hr : 2 * g + 1 ≤ r) (hr' : r ≤ 6 * g + 1) :
    triple g (q * modulus g + r) := by
  have hq' : modulus g ≤ q * modulus g := by
    simpa using Nat.mul_le_mul_right (modulus g) (show 1 ≤ q by omega)
  by_cases h : r ≤ 4 * g + 2
  · obtain ⟨x, y, hx, hx', hy, hy', hs⟩ :=
      split_sum (a := g) (b := 2 * g + 1) (c := g) (d := 2 * g)
        (s := r - 1) (by omega) (by omega) (by omega) (by omega)
    exact ⟨1, x, q * modulus g + y, by omega, by unfold modulus at hq' ⊢; omega,
      one, initialLow hx hx', low_shift ⟨hy, hy'⟩, by omega⟩
  · obtain ⟨u, w, hu, hu', hw, hw', hs⟩ :=
      split_sum (a := 2 * g + 1) (b := 4 * g + 1) (c := g) (d := 2 * g)
        (s := r) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨x, y, hx, hxy, hy, hsum⟩ :=
      distinct_pair_sum (a := g) (b := 2 * g + 1) hu (by omega)
    exact ⟨x, y, q * modulus g + w, hxy, by unfold modulus at hq' ⊢; omega,
      initialLow hx (by omega), initialLow (by omega) hy, low_shift ⟨hw, hw'⟩, by omega⟩

private theorem SumfreeCandidate.high_gap {g q r : ℕ} (hg : 2 ≤ g)
    (hr : 7 * g + 2 ≤ r) (hr' : r ≤ 11 * g + 2) :
    triple g (q * modulus g + r) := by
  by_cases h : r ≤ 9 * g + 2
  · obtain ⟨x, y, hx, hx', hy, hy', hs⟩ :=
      split_sum (a := g) (b := 2 * g) (c := 6 * g + 1) (d := 7 * g + 1)
        (s := r - 1) (by omega) (by omega) (by omega) (by omega)
    cases q with
    | zero =>
      exact ⟨1, x, y, by omega, by omega, one, initialLow hx (by omega),
        initialHigh hy hy', by simp; omega⟩
    | succ q =>
      have hq : modulus g ≤ (q + 1) * modulus g := by
        simpa using Nat.mul_le_mul_right (modulus g) (show 1 ≤ q + 1 by omega)
      exact ⟨1, y, (q + 1) * modulus g + x, by omega, by unfold modulus at hq ⊢; omega,
        one, initialHigh hy hy', low_shift ⟨hx, hx'⟩, by omega⟩
  · obtain ⟨u, w, hu, hu', hw, hw', hs⟩ :=
      split_sum (a := 2 * g + 1) (b := 4 * g + 1) (c := 6 * g + 2) (d := 7 * g + 1)
        (s := r) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨x, y, hx, hxy, hy, hsum⟩ :=
      distinct_pair_sum (a := g) (b := 2 * g + 1) hu (by omega)
    exact ⟨x, y, q * modulus g + w, hxy, by omega, initialLow hx (by omega),
      initialLow (by omega) hy, high_shift ⟨hw, hw'⟩, by omega⟩

theorem SumfreeCandidate.cover {g z : ℕ} (hg : 2 ≤ g)
    (hz : g + 1 < z) (hn : ¬ mem g z) : triple g z := by
  let q := z / modulus g
  let r := z % modulus g
  have hzqr : q * modulus g + r = z := by
    have h := Nat.mod_add_div z (modulus g)
    dsimp [q, r]
    simpa only [Nat.mul_comm, Nat.add_comm] using h
  have hnr : ¬ low g r ∧ ¬ high g r :=
    ⟨fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  have hr : r < modulus g := Nat.mod_lt _ (by unfold modulus; omega)
  cases hq : q with
  | zero =>
    have heq : r = z := by simpa [hq] using hzqr
    have hsmall := (small (heq ▸ hr)).not.mp hn
    by_cases h : z ≤ 6 * g
    · exact initial_gap hg (by omega) h
    · refine (show 0 * modulus g + z = z by simp) ▸ ?_
      exact high_gap hg (by omega) (by unfold modulus at hr; omega)
  | succ q' =>
    by_cases hrl : r < g
    · have h := high_gap (q := q') (r := r + modulus g) hg
        (by unfold modulus; omega) (by unfold modulus; omega)
      have hh : q' * modulus g + (r + modulus g) = z := by
        rw [hq, Nat.succ_mul] at hzqr
        omega
      exact hh ▸ h
    · rcases hnr with ⟨hl, hh⟩
      unfold low at hl
      unfold high at hh
      rw [← hzqr]
      by_cases h : r ≤ 6 * g + 1
      · exact low_gap hg (by omega) (by omega) h
      · exact high_gap hg (by omega) (by unfold modulus at hr; omega)

private theorem SumfreeCandidate.residue_cases {g z : ℕ} (hz : mem g z) :
    (z = 1 ∧ z % modulus g = 1) ∨
    (z = 2 * g + 1 ∧ z % modulus g = 2 * g + 1) ∨
    (z = 6 * g + 1 ∧ z % modulus g = 6 * g + 1) ∨
    low g (z % modulus g) ∨ high g (z % modulus g) := by
  rcases hz with rfl | rfl | rfl | hz | hz
  · exact Or.inl ⟨rfl, Nat.mod_eq_of_lt (by unfold modulus; omega)⟩
  · exact Or.inr (Or.inl ⟨rfl, Nat.mod_eq_of_lt (by unfold modulus; omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.mod_eq_of_lt (by unfold modulus; omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))

private theorem SumfreeCandidate.wrap_cases {g s r : ℕ} (hs : s < 3 * modulus g)
    (hr : r = s % modulus g) :
    s = r ∨ s = r + modulus g ∨ s = r + 2 * modulus g := by
  have hm : 0 < modulus g := by unfold modulus; omega
  have hd : s / modulus g < 3 := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hs)
  have he := Nat.mod_add_div s (modulus g)
  rw [← hr] at he
  generalize s / modulus g = d at hd he
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd' with h | h | h
  · left
    simpa [h] using he.symm
  · right
    left
    simpa [h] using he.symm
  · right
    right
    simpa [h, Nat.mul_comm] using he.symm

private theorem SumfreeCandidate.no_residue {g a b c : ℕ}
    (hg : 2 ≤ g) (hab : a < b) (hbc : b < c)
    (ha : mem g a) (hb : mem g b) (hc : mem g c) :
    ¬ (low g ((a + b + c) % modulus g) ∨ high g ((a + b + c) % modulus g)) := by
  have ha' := residue_cases ha
  have hb' := residue_cases hb
  have hc' := residue_cases hc
  let r := a % modulus g + b % modulus g + c % modulus g
  have hmod : (a + b + c) % modulus g = r % modulus g := by
    dsimp [r]
    calc
      _ = ((a + b) % modulus g + c) % modulus g :=
        (Nat.mod_add_mod (a + b) (modulus g) c).symm
      _ = ((a % modulus g + b % modulus g) % modulus g + c) % modulus g :=
        congrArg (fun n => (n + c) % modulus g) (Nat.add_mod a b (modulus g))
      _ = _ := (Nat.mod_add_mod (a % modulus g + b % modulus g) (modulus g) c).trans
        (Nat.add_mod_mod (a % modulus g + b % modulus g) c (modulus g)).symm
  rw [hmod]
  have hsize : r < 3 * modulus g := by
    dsimp [r]
    have hm : 0 < modulus g := by unfold modulus; omega
    have := Nat.mod_lt a hm
    have := Nat.mod_lt b hm
    have := Nat.mod_lt c hm
    omega
  have hw := wrap_cases hsize (rfl : r % modulus g = r % modulus g)
  clear ha hb hc hmod hsize
  intro h
  dsimp only [r] at hw h
  unfold low high at ha' hb' hc' h
  generalize hares : a % modulus g = ra at ha' hw h
  generalize hbres : b % modulus g = rb at hb' hw h
  generalize hcres : c % modulus g = rc at hc' hw h
  generalize (ra + rb + rc) % modulus g = rz at hw h
  clear hares hbres hcres
  unfold modulus at hw
  rcases ha' with ha' | ha' | ha' | ha' | ha' <;>
    rcases hb' with hb' | hb' | hb' | hb' | hb' <;>
    rcases hc' with hc' | hc' | hc' | hc' | hc' <;> omega

theorem SumfreeCandidate.excludes {g z : ℕ} (hg : 2 ≤ g) (hz : triple g z) :
    ¬ mem g z := by
  rintro hmem
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc, rfl⟩ := hz
  rcases hmem with h | h | h | h | h
  · have := positive hg ha
    omega
  · have hA := (small (g := g) (z := a) (by unfold modulus; omega)).mp ha
    have hB := (small (g := g) (z := b) (by unfold modulus; omega)).mp hb
    have hC := (small (g := g) (z := c) (by unfold modulus; omega)).mp hc
    omega
  · have hA := (small (g := g) (z := a) (by unfold modulus; omega)).mp ha
    have hB := (small (g := g) (z := b) (by unfold modulus; omega)).mp hb
    have hC := (small (g := g) (z := c) (by unfold modulus; omega)).mp hc
    omega
  · exact no_residue hg hab hbc ha hb hc (Or.inl h)
  · exact no_residue hg hab hbc ha hb hc (Or.inr h)
