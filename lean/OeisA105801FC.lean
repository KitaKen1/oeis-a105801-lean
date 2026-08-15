import FormalConjectures.OEIS.«105801»

/-!
# OEIS A105801: the exact Formal Conjectures target

This file imports the current `research open` statement and proves it.  For the transformed
values `y n = 5 * a n + 1`, an even branch averages a pair and an odd branch triples its sum.
Finite averaging runs lead to two consecutive triple branches, raising the common 3-adic
divisibility by one.
-/

namespace OeisA105801Proof

private abbrev Pair := ℕ × ℕ

private def scale (c : ℕ) (p : Pair) : Pair :=
  (c * p.1, c * p.2)

private def halfStep (p : Pair) : Pair :=
  (p.2, (p.1 + p.2) / 2)

private def tripleStep (p : Pair) : Pair :=
  (p.2, 3 * (p.1 + p.2))

private def next (p : Pair) : Pair :=
  if (p.1 + p.2) % 2 = 0 then halfStep p else tripleStep p

private def Positive (p : Pair) : Prop :=
  0 < p.1 ∧ 0 < p.2

private def Unequal (p : Pair) : Prop :=
  p.1 ≠ p.2

private def BothOdd (p : Pair) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 1

private def BothEven (p : Pair) : Prop :=
  p.1 % 2 = 0 ∧ p.2 % 2 = 0

private def OddEven (p : Pair) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 0

private def EvenOdd (p : Pair) : Prop :=
  p.1 % 2 = 0 ∧ p.2 % 2 = 1

private def gap (p : Pair) : ℕ :=
  if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2

private inductive Reaches : Pair → Pair → Prop
  | refl (p : Pair) : Reaches p p
  | tail {p q : Pair} : Reaches p q → Reaches p (next q)

namespace Reaches

lemma trans {p q r : Pair} (hpq : Reaches p q) (hqr : Reaches q r) : Reaches p r := by
  induction hqr with
  | refl => exact hpq
  | tail _ ih => exact Reaches.tail ih

end Reaches

private lemma sum_even_of_same_parity {u v : ℕ} (h : u % 2 = v % 2) :
    (u + v) % 2 = 0 := by
  omega

private lemma next_eq_halfStep {p : Pair} (h : p.1 % 2 = p.2 % 2) :
    next p = halfStep p := by
  simp [next, sum_even_of_same_parity h]

private lemma next_eq_tripleStep {p : Pair} (h : p.1 % 2 ≠ p.2 % 2) :
    next p = tripleStep p := by
  have hsum : (p.1 + p.2) % 2 = 1 := by omega
  simp [next, hsum]

private lemma positive_halfStep {p : Pair} (hp : Positive p) : Positive (halfStep p) := by
  rcases hp with ⟨hu, hv⟩
  simp only [Positive, halfStep]
  constructor
  · exact hv
  · omega

private lemma unequal_halfStep {p : Pair} (hne : Unequal p)
    (hsame : p.1 % 2 = p.2 % 2) : Unequal (halfStep p) := by
  have hsum := sum_even_of_same_parity hsame
  simp only [Unequal, halfStep]
  intro h
  apply hne
  omega

private lemma gap_halfStep_lt {p : Pair} (hne : Unequal p)
    (hsame : p.1 % 2 = p.2 % 2) : gap (halfStep p) < gap p := by
  have hsum := sum_even_of_same_parity hsame
  rcases le_total p.1 p.2 with huv | hvu
  · have huv' : p.1 < p.2 := lt_of_le_of_ne huv hne
    have havg : (p.1 + p.2) / 2 < p.2 := by omega
    have hnle : ¬p.2 ≤ (p.1 + p.2) / 2 := by omega
    simp [gap, halfStep, huv, hnle]
    omega
  · have hvu' : p.2 < p.1 := lt_of_le_of_ne hvu (Ne.symm hne)
    have havg : p.2 < (p.1 + p.2) / 2 := by omega
    have hnle : ¬p.1 ≤ p.2 := by omega
    simp [gap, halfStep, hnle, havg.le]
    omega

private lemma positive_tripleStep {p : Pair} (hp : Positive p) : Positive (tripleStep p) := by
  rcases hp with ⟨hu, hv⟩
  simp [Positive, tripleStep]
  omega

private lemma unequal_tripleStep {p : Pair} (hp : Positive p) : Unequal (tripleStep p) := by
  rcases hp with ⟨hu, hv⟩
  simp [Unequal, tripleStep]
  omega

private lemma reaches_oddEven_of_bothOdd :
    ∀ p : Pair, Positive p → Unequal p → BothOdd p →
      ∃ q : Pair, Reaches p q ∧ Positive q ∧ Unequal q ∧ OddEven q := by
  intro p
  refine (measure gap).wf.induction p
    (C := fun p => Positive p → Unequal p → BothOdd p →
      ∃ q : Pair, Reaches p q ∧ Positive q ∧ Unequal q ∧ OddEven q) ?_
  intro p ih hp hne hodd
  let q := halfStep p
  have hsame : p.1 % 2 = p.2 % 2 := hodd.1.trans hodd.2.symm
  have hnext : next p = q := by simpa [q] using next_eq_halfStep hsame
  have hpq : Reaches p q := by simpa [hnext] using Reaches.tail (Reaches.refl p)
  have hqpos : Positive q := by simpa [q] using positive_halfStep hp
  have hqne : Unequal q := by simpa [q] using unequal_halfStep hne hsame
  have hqgap : gap q < gap p := by simpa [q] using gap_halfStep_lt hne hsame
  have hqfirst : q.1 % 2 = 1 := by simpa [q, halfStep] using hodd.2
  by_cases heven : q.2 % 2 = 0
  · exact ⟨q, hpq, hqpos, hqne, hqfirst, heven⟩
  · have hqodd : q.2 % 2 = 1 := by omega
    obtain ⟨r, hqr, hrpos, hrne, hrorient⟩ :=
      ih q hqgap hqpos hqne ⟨hqfirst, hqodd⟩
    exact ⟨r, hpq.trans hqr, hrpos, hrne, hrorient⟩

private lemma reaches_evenOdd_of_bothEven :
    ∀ p : Pair, Positive p → Unequal p → BothEven p →
      ∃ q : Pair, Reaches p q ∧ Positive q ∧ Unequal q ∧ EvenOdd q := by
  intro p
  refine (measure gap).wf.induction p
    (C := fun p => Positive p → Unequal p → BothEven p →
      ∃ q : Pair, Reaches p q ∧ Positive q ∧ Unequal q ∧ EvenOdd q) ?_
  intro p ih hp hne heven
  let q := halfStep p
  have hsame : p.1 % 2 = p.2 % 2 := heven.1.trans heven.2.symm
  have hnext : next p = q := by simpa [q] using next_eq_halfStep hsame
  have hpq : Reaches p q := by simpa [hnext] using Reaches.tail (Reaches.refl p)
  have hqpos : Positive q := by simpa [q] using positive_halfStep hp
  have hqne : Unequal q := by simpa [q] using unequal_halfStep hne hsame
  have hqgap : gap q < gap p := by simpa [q] using gap_halfStep_lt hne hsame
  have hqfirst : q.1 % 2 = 0 := by simpa [q, halfStep] using heven.2
  by_cases hodd : q.2 % 2 = 1
  · exact ⟨q, hpq, hqpos, hqne, hqfirst, hodd⟩
  · have hqeven : q.2 % 2 = 0 := by omega
    obtain ⟨r, hqr, hrpos, hrne, hrorient⟩ :=
      ih q hqgap hqpos hqne ⟨hqfirst, hqeven⟩
    exact ⟨r, hpq.trans hqr, hrpos, hrne, hrorient⟩

private lemma reaches_oddEven_of_evenOdd {p : Pair} (hp : Positive p)
    (horient : EvenOdd p) :
    ∃ q : Pair, Reaches p q ∧ Positive q ∧ Unequal q ∧ OddEven q := by
  rcases horient with ⟨hu, hv⟩
  let r := tripleStep p
  have hmixed : p.1 % 2 ≠ p.2 % 2 := by omega
  have hnext : next p = r := by simpa [r] using next_eq_tripleStep hmixed
  have hpr : Reaches p r := by simpa [hnext] using Reaches.tail (Reaches.refl p)
  have hrpos : Positive r := by simpa [r] using positive_tripleStep hp
  have hrne : Unequal r := by simpa [r] using unequal_tripleStep hp
  have hrodd : BothOdd r := by
    simp [BothOdd, r, tripleStep]
    omega
  obtain ⟨q, hrq, hqpos, hqne, hqorient⟩ :=
    reaches_oddEven_of_bothOdd r hrpos hrne hrodd
  exact ⟨q, hpr.trans hrq, hqpos, hqne, hqorient⟩

private lemma reaches_oddEven (p : Pair) (hp : Positive p) (hne : Unequal p) :
    ∃ q : Pair, Reaches p q ∧ Positive q ∧ Unequal q ∧ OddEven q := by
  by_cases huodd : p.1 % 2 = 1
  · by_cases hveven : p.2 % 2 = 0
    · exact ⟨p, Reaches.refl p, hp, hne, huodd, hveven⟩
    · have hvodd : p.2 % 2 = 1 := by omega
      exact reaches_oddEven_of_bothOdd p hp hne ⟨huodd, hvodd⟩
  · have hueven : p.1 % 2 = 0 := by omega
    by_cases hvodd : p.2 % 2 = 1
    · exact reaches_oddEven_of_evenOdd hp ⟨hueven, hvodd⟩
    · have hveven : p.2 % 2 = 0 := by omega
      obtain ⟨q, hpq, hqpos, hqne, hqorient⟩ :=
        reaches_evenOdd_of_bothEven p hp hne ⟨hueven, hveven⟩
      obtain ⟨r, hqr, hrpos, hrne, hrorient⟩ :=
        reaches_oddEven_of_evenOdd hqpos hqorient
      exact ⟨r, hpq.trans hqr, hrpos, hrne, hrorient⟩

private def pumped (p : Pair) : Pair :=
  (p.1 + p.2, 3 * p.1 + 4 * p.2)

private lemma double_triple {p : Pair} (horient : OddEven p) :
    next (next p) = scale 3 (pumped p) := by
  rcases horient with ⟨hu, hv⟩
  have hmixed₁ : p.1 % 2 ≠ p.2 % 2 := by omega
  rw [next_eq_tripleStep hmixed₁]
  have hmixed₂ : (tripleStep p).1 % 2 ≠ (tripleStep p).2 % 2 := by
    simp [tripleStep]
    omega
  rw [next_eq_tripleStep hmixed₂]
  simp [tripleStep, scale, pumped]
  omega

private lemma positive_pumped {p : Pair} (hp : Positive p) : Positive (pumped p) := by
  rcases hp with ⟨hu, hv⟩
  simp [Positive, pumped]
  omega

private lemma unequal_pumped {p : Pair} (hp : Positive p) : Unequal (pumped p) := by
  rcases hp with ⟨hu, hv⟩
  simp [Unequal, pumped]
  omega

private lemma reaches_pump (p : Pair) (hp : Positive p) (hne : Unequal p) :
    ∃ q : Pair, Reaches p (scale 3 q) ∧ Positive q ∧ Unequal q := by
  obtain ⟨r, hpr, hrpos, _hrne, hrorient⟩ := reaches_oddEven p hp hne
  let q := pumped r
  have hrr : Reaches r (next (next r)) :=
    Reaches.tail (Reaches.tail (Reaches.refl r))
  have hdouble : next (next r) = scale 3 q := by
    simpa [q] using double_triple hrorient
  exact ⟨q, hpr.trans (hdouble ▸ hrr), positive_pumped hrpos, unequal_pumped hrpos⟩

private lemma next_scale (c : ℕ) (hc : c % 2 = 1) (p : Pair) :
    next (scale c p) = scale c (next p) := by
  rcases p with ⟨u, v⟩
  have hsum : c * u + c * v = c * (u + v) := (Nat.mul_add c u v).symm
  by_cases heven : (u + v) % 2 = 0
  · have hdvd : 2 ∣ u + v := Nat.dvd_iff_mod_eq_zero.mpr heven
    have hscaled : (c * u + c * v) % 2 = 0 := by
      rw [hsum]
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hdvd c)
    have hscaled' : (c * (u + v)) % 2 = 0 := by simpa [hsum] using hscaled
    ext <;>
      simp [next, scale, halfStep, heven, hscaled', hsum, Nat.mul_div_assoc c hdvd]
  · have hodd : (u + v) % 2 = 1 := by omega
    have hscaled : (c * u + c * v) % 2 = 1 := by
      rw [hsum, Nat.mul_mod]
      simp [hc, hodd]
    have hscaled' : (c * (u + v)) % 2 = 1 := by simpa [hsum] using hscaled
    ext <;> simp [next, scale, tripleStep, heven, hscaled', hsum]
    ring

private lemma reaches_scale {p q : Pair} (h : Reaches p q) (c : ℕ) (hc : c % 2 = 1) :
    Reaches (scale c p) (scale c q) := by
  induction h with
  | refl => exact Reaches.refl _
  | tail _ ih => simpa [next_scale c hc] using Reaches.tail ih

private lemma reachable_power (k : ℕ) (p : Pair) (hp : Positive p) (hne : Unequal p) :
    ∃ q : Pair, Reaches p (scale (3 ^ k) q) ∧ Positive q ∧ Unequal q := by
  induction k with
  | zero => exact ⟨p, by simpa [scale] using Reaches.refl p, hp, hne⟩
  | succ k ih =>
      obtain ⟨q, hpq, hqpos, hqne⟩ := ih
      obtain ⟨r, hqr, hrpos, hrne⟩ := reaches_pump q hqpos hqne
      have hc : (3 ^ k) % 2 = 1 := Nat.odd_iff.mp ((by norm_num : Odd 3).pow)
      have hlift := reaches_scale hqr (3 ^ k) hc
      refine ⟨r, hpq.trans ?_, hrpos, hrne⟩
      simpa [scale, pow_succ, Nat.mul_assoc] using hlift

private def orbit : ℕ → Pair
  | 0 => (6, 11)
  | n + 1 => next (orbit n)

private lemma transformed_step (x y : ℕ) :
    next (5 * x + 1, 5 * y + 1) =
      (5 * y + 1,
        5 * (if (x + y) % 2 = 1 then 3 * (x + y) + 1 else (x + y) / 2) + 1) := by
  have hparity : (5 * x + 1 + (5 * y + 1)) % 2 = (x + y) % 2 := by omega
  by_cases hodd : (x + y) % 2 = 1
  · have htrans : (5 * x + 1 + (5 * y + 1)) % 2 = 1 := hparity.trans hodd
    simp [next, tripleStep, hodd, htrans]
    omega
  · have heven : (x + y) % 2 = 0 := by omega
    have htrans : (5 * x + 1 + (5 * y + 1)) % 2 = 0 := hparity.trans heven
    simp [next, halfStep, hodd, htrans]
    omega

private lemma orbit_eq (n : ℕ) :
    orbit n =
      (5 * OeisA105801.a (n + 1) + 1, 5 * OeisA105801.a (n + 2) + 1) := by
  induction n with
  | zero => norm_num [orbit, OeisA105801.a]
  | succ n ih =>
      rw [orbit, ih, transformed_step]
      simp [OeisA105801.a, Nat.add_comm, Nat.add_left_comm]

private lemma reaches_orbit_index {q : Pair} (h : Reaches (orbit 0) q) :
    ∃ n : ℕ, orbit n = q := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, rfl⟩

private lemma orbit_from_scaled (c m : ℕ) (hc : c % 2 = 1) (q : Pair)
    (hm : orbit m = scale c q) :
    ∀ t : ℕ, ∃ r : Pair, orbit (m + t) = scale c r := by
  intro t
  induction t with
  | zero => exact ⟨q, by simpa using hm⟩
  | succ t ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨next r, ?_⟩
      rw [Nat.add_succ, orbit, hr, next_scale c hc]

private lemma modEq_of_transformed_dvd {c x y : ℕ} (hc : Nat.Coprime c 5)
    (hx : c ∣ 5 * x + 1) (hy : c ∣ 5 * y + 1) : x ≡ y [MOD c] := by
  have hx0 : 5 * x + 1 ≡ 0 [MOD c] := Nat.modEq_zero_iff_dvd.mpr hx
  have hy0 : 5 * y + 1 ≡ 0 [MOD c] := Nat.modEq_zero_iff_dvd.mpr hy
  have hsum : 5 * x + 1 ≡ 5 * y + 1 [MOD c] := hx0.trans hy0.symm
  have hfive : 5 * x ≡ 5 * y [MOD c] := Nat.ModEq.rfl.add_right_cancel hsum
  exact hfive.cancel_left_of_coprime (Nat.coprime_iff_gcd_eq_one.mp hc)

/-- Exact proof of the current Formal Conjectures theorem `OeisA105801.conjecture`. -/
theorem conjecture_solved :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ n : ℕ, m < n →
      OeisA105801.a n ≡ OeisA105801.a (m + 1) [MOD (3 ^ k)] := by
  intro k _hk
  let p : Pair := orbit 0
  have hp : Positive p := by norm_num [p, orbit, Positive]
  have hne : Unequal p := by norm_num [p, orbit, Unequal]
  obtain ⟨q, hpq, _hqpos, _hqne⟩ := reachable_power k p hp hne
  have hp0 : p = orbit 0 := rfl
  obtain ⟨m, hm⟩ := reaches_orbit_index (hp0 ▸ hpq)
  have hcodd : (3 ^ k) % 2 = 1 := Nat.odd_iff.mp ((by norm_num : Odd 3).pow)
  refine ⟨m, ?_⟩
  intro n hmn
  let t := n - (m + 1)
  have hn : n = m + 1 + t := by omega
  rw [hn]
  obtain ⟨r, hr⟩ := orbit_from_scaled (3 ^ k) m hcodd q hm t
  have hr' := hr
  rw [orbit_eq] at hr'
  have hm' := hm
  rw [orbit_eq] at hm'
  have hx : 3 ^ k ∣ 5 * OeisA105801.a (m + 1 + t) + 1 := by
    use r.1
    simpa [scale, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg Prod.fst hr'
  have hy : 3 ^ k ∣ 5 * OeisA105801.a (m + 1) + 1 := by
    use q.1
    simpa [scale] using congrArg Prod.fst hm'
  exact modEq_of_transformed_dvd ((by norm_num : Nat.Coprime 3 5).pow_left k) hx hy

#print axioms conjecture_solved

end OeisA105801Proof
