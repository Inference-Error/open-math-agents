import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Order.Bounds.Basic

/-!
# The maximum in MathOverflow 230382

For a population split into two nonempty groups, maximize the number of
size-r subsets with a prescribed count from the first group. The exceptional
case is a sample of exactly half the population, with population size ≥ 4.
-/

namespace BinomialMaximum

private def count (a b j k : ℕ) : ℕ := a.choose j * b.choose k

def maximum (n r : ℕ) : ℕ :=
  if 4 ≤ n ∧ 2 * r = n then 2 * (n - 2).choose (r - 1)
  else (n - 1).choose (min r (n - r))

private theorem maximum_below {n r : ℕ} (h : 2 * r < n) :
    maximum n r = (n - 1).choose r := by
  simp [maximum, show 2 * r ≠ n by omega, Nat.min_eq_left (show r ≤ n - r by omega)]

private theorem maximum_above {n r : ℕ} (h : n < 2 * r) :
    maximum n r = (n - 1).choose (n - r) := by
  simp [maximum, show 2 * r ≠ n by omega, Nat.min_eq_right (show n - r ≤ r by omega)]

private theorem maximum_middle {n r : ℕ} (hn : 4 ≤ n) (h : 2 * r = n) :
    maximum n r = 2 * (n - 2).choose (r - 1) := by
  simp [maximum, hn, h]

private theorem maximum_complement {n r : ℕ} (hr : r ≤ n) :
    maximum n (n - r) = maximum n r := by
  by_cases h : 2 * r = n
  · rw [show n - r = r by omega]
  · simp [maximum, h, show 2 * (n - r) ≠ n by omega,
      Nat.sub_sub_self hr, min_comm]

private theorem choose_before_le {n r : ℕ} (hr : 0 < r) (h : 2 * r ≤ n) :
    (n - 1).choose (r - 1) ≤ (n - 1).choose r := by
  by_cases he : 2 * r = n
  · exact (Nat.choose_symm_of_eq_add (show n - 1 = (r - 1) + r by omega)).le
  · have hh := Nat.choose_le_succ_of_lt_half_left
        (n := n - 1) (r := r - 1) (by omega)
    rwa [show r - 1 + 1 = r by omega] at hh

private theorem choose_le_maximum {n r : ℕ} (hr : 2 * r ≤ n) :
    (n - 1).choose r ≤ maximum n r := by
  by_cases h : 4 ≤ n ∧ 2 * r = n
  · rw [maximum_middle h.1 h.2]
    have hpascal := Nat.choose_eq_choose_pred_add
      (n := n - 1) (k := r) (by omega) (by omega)
    have hmiddle := Nat.choose_le_middle r (n - 2)
    rw [show (n - 2) / 2 = r - 1 by omega] at hmiddle
    rw [show n - 1 - 1 = n - 2 by omega] at hpascal
    omega
  · simp [maximum, h, Nat.min_eq_left (show r ≤ n - r by omega)]

-- With a half-size sample, complementation pairs two distinct choices
-- of the count from an odd-sized first group.
private theorem odd_group_half (a b j k r : ℕ) (hodd : a % 2 = 1)
    (hsize : a + b = 2 * r) (hsum : j + k = r) (hj : j ≤ a) (hk : k ≤ b) :
    2 * count a b j k ≤ (2 * r).choose r := by
  let i : ℕ × ℕ := (j, k)
  let i' : ℕ × ℕ := (a - j, b - k)
  have hd : i ≠ i' := by
    intro he
    have hfst := congrArg Prod.fst he
    change j = a - j at hfst
    omega
  have hsubset : ({i, i'} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_antidiagonal.mpr hsum
    · apply Finset.mem_antidiagonal.mpr
      change a - j + (b - k) = r
      omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => count a b p.1 p.2)
    hsubset (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hd), Finset.sum_singleton] at hle
  change count a b j k + count a b (a - j) (b - k) ≤ _ at hle
  simp only [count, Nat.choose_symm hj, Nat.choose_symm hk] at hle
  rw [← Nat.add_choose_eq, hsize] at hle
  simpa [two_mul, count] using hle

private theorem one_group (b j k : ℕ) (hj : j ≤ 1)
    (h : 2 * (j + k) ≤ 1 + b) : count 1 b j k ≤ maximum (1 + b) (j + k) := by
  have hm := choose_le_maximum h
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa [count] using hm
  · have hc := choose_before_le (show 0 < 1 + k by omega) h
    simpa [count, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc.trans hm

private theorem count_le_maximum_aux (n : ℕ) : ∀ a b j k : ℕ,
    1 ≤ a → 1 ≤ b → a + b = n → j ≤ a → k ≤ b →
    count a b j k ≤ maximum n (j + k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices low : ∀ a b j k : ℕ, 1 ≤ a → 1 ≤ b → a + b = n → j ≤ a → k ≤ b →
        2 * (j + k) ≤ n → count a b j k ≤ maximum n (j + k) by
      intro a b j k ha hb hn hj hk
      by_cases h : 2 * (j + k) ≤ n
      · exact low a b j k ha hb hn hj hk h
      · have hc := low a b (a - j) (b - k) ha hb hn (by omega) (by omega) (by omega)
        rw [show a - j + (b - k) = n - (j + k) by omega,
          maximum_complement (show j + k ≤ n by omega)] at hc
        simpa [count, Nat.choose_symm hj, Nat.choose_symm hk] using hc
    intro a b j k ha hb hn hj hk hlow
    by_cases ha1 : a = 1
    · subst a
      subst n
      exact one_group b j k hj hlow
    by_cases hb1 : b = 1
    · subst b
      subst n
      simpa [count, Nat.mul_comm, Nat.add_comm] using
        one_group a k j hk (by omega)
    let r := j + k
    have hr : r = j + k := rfl
    change count a b j k ≤ maximum n r
    have hlow' : 2 * r ≤ n := hlow
    by_cases hzero : r = 0
    · have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      rw [hzero, hj0, hk0, maximum_below (show 2 * 0 < n by omega)]
      simp [count]
    -- Remove one member of the first group and apply Pascal’s identity.
    have step (a b j k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : a + b = n)
        (hj : j ≤ a) (hk : k ≤ b) (hr : j + k = r)
        (he : 2 * r + 1 = n → a % 2 = 0) : count a b j k ≤ maximum n r := by
      have bound (j' k' : ℕ) : count (a - 1) b j' k' ≤ maximum (n - 1) (j' + k') := by
        by_cases hj' : j' ≤ a - 1
        · by_cases hk' : k' ≤ b
          · exact ih (n - 1) (by omega) (a - 1) b j' k' (by omega) (by omega)
              (by omega) hj' hk'
          · simp [count, Nat.choose_eq_zero_of_lt (show b < k' by omega)]
        · simp [count, Nat.choose_eq_zero_of_lt (show a - 1 < j' by omega)]
      have withChosen (hj0 : j ≠ 0) :
          count (a - 1) b (j - 1) k ≤ (n - 2).choose (r - 1) := by
        have hbound := bound (j - 1) k
        rw [show j - 1 + k = r - 1 by omega,
          maximum_below (show 2 * (r - 1) < n - 1 by omega),
          show n - 1 - 1 = n - 2 by omega] at hbound
        exact hbound
      have pascalBound (u : ℕ) (hWithout : count (a - 1) b j k ≤ u) :
          count a b j k ≤ u + (n - 2).choose (r - 1) := by
        by_cases h : j = 0
        · have hh : count a b j k = count (a - 1) b j k := by simp [count, h]
          omega
        · have hh : count a b j k = count (a - 1) b j k + count (a - 1) b (j - 1) k := by
            unfold count
            rw [Nat.choose_eq_choose_pred_add (show 0 < a by omega) (show 0 < j by omega),
              Nat.add_mul, add_comm]
          have := withChosen h
          omega
      by_cases hmid : 2 * r = n
      · have hs := bound j k
        rw [hr, maximum_above (show n - 1 < 2 * r by omega),
          show n - 1 - 1 = n - 2 by omega, show n - 1 - r = r - 1 by omega] at hs
        rw [maximum_middle (by omega) hmid, two_mul]
        exact pascalBound _ hs
      · rw [maximum_below (show 2 * r < n by omega),
          Nat.choose_eq_choose_pred_add (show 0 < n - 1 by omega) (show 0 < r by omega),
          show n - 1 - 1 = n - 2 by omega, add_comm]
        apply pascalBound
        -- At the middle of the smaller population, use the odd-group bound.
        by_cases hnear : 2 * r + 1 = n
        · by_cases hj' : j ≤ a - 1
          · have hh := odd_group_half (a - 1) b j k r (by have := he hnear; omega)
                (by omega) hr hj' hk
            have hpascal := Nat.choose_eq_choose_pred_add
              (n := 2 * r) (k := r) (by omega) (by omega)
            have hsym := Nat.choose_symm_of_eq_add (show 2 * r - 1 = (r - 1) + r by omega)
            rw [hsym, show 2 * r - 1 = n - 2 by omega] at hpascal
            omega
          · simp [count, Nat.choose_eq_zero_of_lt (show a - 1 < j by omega)]
        · have hs := bound j k
          rwa [hr, maximum_below (show 2 * r < n - 1 by omega),
            show n - 1 - 1 = n - 2 by omega] at hs
    by_cases h : 2 * r + 1 = n ∧ a % 2 = 1
    · have hs := step b a k j (by omega) (by omega) (by omega) hk hj (by omega) (by omega)
      simpa [count, Nat.mul_comm] using hs
    · exact step a b j k (by omega) (by omega) hn hj hk hr.symm (by omega)

/-- The bound is achieved, including the half-population exception. -/
theorem exact_maximum (n r : ℕ) (hn : 2 ≤ n) (hr : r ≤ n) :
    IsGreatest {x : ℕ | ∃ a b j : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n ∧ j ≤ r ∧
      x = a.choose j * b.choose (r - j)} (maximum n r) := by
  constructor
  · by_cases hmid : 4 ≤ n ∧ 2 * r = n
    · rw [maximum_middle hmid.1 hmid.2]
      exact ⟨2, n - 2, 1, by omega, by omega, by omega, by omega, by simp⟩
    · by_cases hlow : r ≤ n - r
      · rw [maximum, if_neg hmid, Nat.min_eq_left hlow]
        exact ⟨1, n - 1, 0, by omega, by omega, by omega, by omega, by simp⟩
      · rw [maximum, if_neg hmid, Nat.min_eq_right (by omega : n - r ≤ r)]
        exact ⟨1, n - 1, 1, by omega, by omega, by omega, by omega, by
          rw [Nat.choose_self, one_mul]
          exact (Nat.choose_symm_of_eq_add (by omega : n - 1 = (n - r) + (r - 1)))⟩
  · rintro x ⟨a, b, j, ha, hb, hab, hj, rfl⟩
    by_cases hja : j ≤ a
    · by_cases hkb : r - j ≤ b
      · have h := count_le_maximum_aux n a b j (r - j) ha hb hab hja hkb
        rwa [show j + (r - j) = r by omega] at h
      · simp [Nat.choose_eq_zero_of_lt (show b < r - j by omega)]
    · simp [Nat.choose_eq_zero_of_lt (show a < j by omega)]

/-- Even with no majority sample, the proposed value is strictly too small. -/
theorem midpoint_strict (t : ℕ) (ht : 2 ≤ t) :
    (2 * t - 1).choose t < maximum (2 * t) t := by
  rw [maximum_middle (by omega) rfl]
  have hratio := Nat.choose_succ_right_eq (2 * t - 2) (t - 1)
  rw [show t - 1 + 1 = t by omega, show 2 * t - 2 - (t - 1) = t - 1 by omega] at hratio
  have hp : 0 < (2 * t - 2).choose (t - 1) := Nat.choose_pos (by omega)
  have hmul : (2 * t - 2).choose t * t < (2 * t - 2).choose (t - 1) * t := by
    rw [hratio]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  have hpascal := Nat.choose_eq_choose_pred_add
    (n := 2 * t - 1) (k := t) (by omega) (by omega)
  rw [show 2 * t - 1 - 1 = 2 * t - 2 by omega] at hpascal
  omega

/-- Refutation of the Left to Solve statement `mo-230382`, at N = 5000 and r = 2500. -/
theorem original_guess_false : ¬ (∀ N r : ℕ, 5000 ≤ N → 1 ≤ r → r ≤ N →
    IsGreatest {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧
      x = m₀.choose j * m₁.choose (r - j)} ((N - 1).choose r)) := by
  intro h
  have hg := h 5000 2500 (by decide) (by decide) (by decide)
  have hmax := exact_maximum 5000 2500 (by decide) (by decide)
  have hstrict := midpoint_strict 2500 (by decide)
  exact (not_le_of_gt hstrict) (hg.2 hmax.1)

end BinomialMaximum
