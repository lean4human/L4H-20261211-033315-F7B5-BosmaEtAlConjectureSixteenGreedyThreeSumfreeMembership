import SumfreePrefix

open SumfreeCandidate SumfreePrefix

private theorem SumfreePeriod.post {g z : ℕ} (hz : 6 * g + 1 < z) :
    mem g z ↔ low g (z % modulus g) ∨ high g (z % modulus g) := by
  unfold mem
  simp [show z ≠ 1 by omega, show z ≠ 2 * g + 1 by omega, ne_of_gt hz]

private theorem SumfreePeriod.shift {g q r : ℕ} (hr : r < modulus g) :
    (q * modulus g + r) % modulus g = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem SumfreePeriod.hole {g q r : ℕ} (hgt : 6 * g + 1 < q * modulus g + r)
    (hr : r < modulus g) (hn : ¬ low g r) (hn' : ¬ high g r) :
    ¬ mem g (q * modulus g + r) := by
  rw [post hgt, shift hr]
  exact not_or.mpr ⟨hn, hn'⟩

private theorem SumfreePeriod.initial {g : ℕ} (hg : 2 ≤ g) {n : ℕ} (hn : n ≤ g) :
    head g n = g + 1 + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n ≤ g := by omega
    apply unique_next hg
    · rw [ih hn']
      omega
    · apply (small (by unfold modulus; omega)).mpr
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rw [ih hn']
      intro z h₁ h₂
      omega

private theorem SumfreePeriod.before_tail {g : ℕ} (hg : 2 ≤ g) :
    head g (g + 1) = 6 * g + 1 := by
  apply unique_next (n := g) hg
  · rw [initial hg le_rfl]
    omega
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [initial hg le_rfl]
    intro z h₁ h₂ h
    have := (small (g := g) (by unfold modulus; omega)).mp h
    omega

private def SumfreePeriod.length (g : ℕ) : ℕ := 2 * g + 1

private def SumfreePeriod.tail (g k : ℕ) : ℕ :=
  let q := k / length g
  let r := k % length g
  if r < g then q * modulus g + (6 * g + 2 + r)
  else (q + 1) * modulus g + r

private theorem SumfreePeriod.tail_properties {g k : ℕ} (hg : 2 ≤ g) :
    6 * g + 1 < tail g k ∧ mem g (tail g k) := by
  let q := k / length g
  let r := k % length g
  have hr : r < 2 * g + 1 := Nat.mod_lt _ (by unfold length; omega)
  have hm : modulus g ≤ (q + 1) * modulus g := by
    rw [Nat.add_mul, one_mul]
    exact Nat.le_add_left _ _
  change 6 * g + 1 < (if r < g then _ else _) ∧ mem g (if r < g then _ else _)
  by_cases h : r < g
  · simp only [ite_eq_left h]
    have hgt : 6 * g + 1 < q * modulus g + (6 * g + 2 + r) := by omega
    refine ⟨hgt, (post hgt).mpr (Or.inr ?_)⟩
    rw [shift (by unfold modulus; omega)]
    exact ⟨by omega, by omega⟩
  · simp only [ite_eq_right h]
    have hgt : 6 * g + 1 < (q + 1) * modulus g + r := by unfold modulus at hm ⊢; omega
    refine ⟨hgt, (post hgt).mpr (Or.inl ?_)⟩
    rw [shift (by unfold modulus; omega)]
    exact ⟨by omega, by omega⟩

private theorem SumfreePeriod.tail_next {g k : ℕ} (hg : 2 ≤ g) :
    tail g k < tail g (k + 1) ∧
      ∀ z, tail g k < z → z < tail g (k + 1) → ¬ mem g z := by
  let q := k / length g
  let r := k % length g
  have hP : 0 < length g := by unfold length; omega
  have hr : r < length g := Nat.mod_lt _ hP
  have hk : k = r + q * length g := by
    dsimp [q, r]
    simpa only [Nat.mul_comm] using (Nat.mod_add_div k (length g)).symm
  have hk₁ : k + 1 = r + 1 + q * length g := by omega
  have h₀ : 6 * g + 1 < tail g k := (tail_properties hg).1
  have hstep (hlt : r + 1 < length g) :
      (k + 1) / length g = q ∧ (k + 1) % length g = r + 1 := by
    rw [hk₁, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, rfl⟩
  by_cases hlt : r + 1 < length g
  · obtain ⟨hd, hm⟩ := hstep hlt
    have ht : tail g (k + 1) =
        if r + 1 < g then q * modulus g + (6 * g + 2 + (r + 1))
        else (q + 1) * modulus g + (r + 1) := by simp only [tail, hd, hm]
    rw [ht]
    have htk : tail g k =
        if r < g then q * modulus g + (6 * g + 2 + r)
        else (q + 1) * modulus g + r := rfl
    rw [htk] at h₀ ⊢
    by_cases h : r + 1 < g
    · rw [ite_eq_left (show r < g by omega), ite_eq_left h]
      exact ⟨by omega, fun z hz hz' => by omega⟩
    by_cases hp : r < g
    · rw [ite_eq_left hp] at h₀
      rw [ite_eq_left hp, ite_eq_right h]
      have he : r + 1 = g := by omega
      rw [he]
      have htop : q * modulus g + (6 * g + 2 + r) = q * modulus g + (7 * g + 1) := by omega
      rw [htop] at h₀ ⊢
      simp only [Nat.add_mul, one_mul]
      refine ⟨by unfold modulus; omega, ?_⟩
      intro z hz hz'
      by_cases hleft : z < q * modulus g + modulus g
      · let w := z - q * modulus g
        have heq : z = q * modulus g + w := by dsimp [w]; omega
        rw [heq]
        apply hole (by omega) (by dsimp [w]; omega)
        · unfold low
          dsimp [w]
          omega
        · unfold high
          dsimp [w]
          omega
      · let w := z - ((q + 1) * modulus g)
        have heq : z = (q + 1) * modulus g + w := by
          dsimp [w]
          simp only [Nat.add_mul, one_mul]
          omega
        rw [heq]
        have hsmall : w < g := by
          dsimp [w]
          simp only [Nat.add_mul, one_mul]
          omega
        exact hole (by omega) (by unfold modulus; omega)
          (by unfold low; omega) (by unfold high; omega)
    · rw [ite_eq_right hp, ite_eq_right h]
      exact ⟨by omega, fun z hz hz' => by omega⟩
  · have he : r + 1 = length g := by omega
    have hk₂ : k + 1 = (q + 1) * length g := by rw [hk₁, he, Nat.add_mul, one_mul, Nat.add_comm]
    have hdiv : (k + 1) / length g = q + 1 := by rw [hk₂, Nat.mul_div_cancel _ hP]
    have hmod : (k + 1) % length g = 0 := by rw [hk₂, Nat.mul_mod_left]
    have hrg : ¬ r < g := by unfold length at he; omega
    have htk : tail g k = (q + 1) * modulus g + r := by
      change (if r < g then _ else _) = _
      exact ite_eq_right hrg
    have htk' : tail g (k + 1) = (q + 1) * modulus g + (6 * g + 2) := by
      simp only [tail, hdiv, hmod, ite_eq_left (show 0 < g by omega), Nat.add_zero]
    rw [htk, htk'] at ⊢
    refine ⟨by unfold length at he; omega, ?_⟩
    intro z hz hz'
    let w := z - ((q + 1) * modulus g)
    have hw : z = (q + 1) * modulus g + w := by dsimp [w]; omega
    have hlow : 2 * g < w := by unfold length at he; dsimp [w]; omega
    have hhigh : w < 6 * g + 2 := by dsimp [w]; omega
    rw [hw]
    exact hole (by rw [htk] at h₀; omega) (by unfold modulus; omega)
      (by unfold low; omega) (by unfold high; omega)

private theorem SumfreePeriod.head_tail {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    head g (g + 2 + k) = tail g k := by
  induction k with
  | zero =>
    have ht : tail g 0 = 6 * g + 2 := by
      simp [tail, show 0 < g by omega]
    simp only [Nat.add_zero, ht]
    apply unique_next (n := g + 1) hg
    · rw [before_tail hg]
      omega
    · simpa [ht] using (tail_properties (k := 0) hg).2
    · rw [before_tail hg]
      intro z hz hz'
      omega
  | succ k ih =>
    change head g ((g + 2 + k) + 1) = _
    apply unique_next hg
    · rw [ih]
      exact (tail_next hg).1
    · exact (tail_properties hg).2
    · rw [ih]
      exact (tail_next hg).2

theorem SumfreePeriod.periodic {g n : ℕ} (hg : 2 ≤ g) (hn : g + 1 < n) :
    head g (n + (2 * g + 1)) % modulus g = head g n % modulus g := by
  let k := n - (g + 2)
  have he : n = g + 2 + k := by dsimp [k]; omega
  have hP : 0 < length g := by unfold length; omega
  have hp : k + length g = k + 1 * length g := by simp
  have hd : (k + length g) / length g = k / length g + 1 := by
    rw [hp, Nat.add_mul_div_right _ _ hP]
  have hm : (k + length g) % length g = k % length g := Nat.add_mod_right _ _
  change head g (n + length g) % modulus g = head g n % modulus g
  rw [he, Nat.add_assoc, head_tail hg, head_tail hg]
  simp only [tail, hd, hm]
  split_ifs <;>
    simp only [Nat.add_mul, one_mul] <;>
    rw [show ∀ A B M : ℕ, A + M + B = A + B + M by intros; omega, Nat.add_mod_right]
