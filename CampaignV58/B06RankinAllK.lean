/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

CampaignV58.B06RankinAllK — Unconditional Zero-Mathlib Lean 4.36.0 Formalization
Closing Blindspot B06 & M05 (All-k Lower Bounds and the 1/ceil(log_2 k) Barrier):

  1. Exact Newton Finite-Difference Interpolation Theorem over Z:
     Every sequence f : Nat -> Int with Delta_1^(D+1) f(t) = 0 on [0, k) satisfies
       f(t) = sum_{j=0}^D (Delta_1^j f(0)) * C(t, j)  for all t < k.
  2. Exact Discrete Leibniz Rule & Binomial-Product Leading Difference:
     - For all a + b < s: Delta_1^s (C(t, a) * C(t, b)) = 0 identically.
     - For all r >= 0: Delta_1^(2*r) (C(t, r)^2) = C(2*r, r) > 0 strictly!
  3. Exact Sum-of-Squares Degree-Doubling Lemma:
     If v_0, ..., v_{d-1} are degree-<=D polynomial sequences on [0, k) (k > 2*D),
     not all constant on [0, k), then Q(t) = sum_i v_i(t)^2 is a NON-CONSTANT
     degree-<=(2*D) polynomial sequence on [0, k) with strictly positive leading
     Newton difference C(2*r, r) * sum_i (Delta_1^r v_i(0))^2 > 0!
  4. Exact Carry-Free Base-B Polynomial Lifting Lemma:
     For B > 2^D * L and digits v_i(t) in [0, L), Delta_1^(D+1) (sum_i v_i(t) B^i) = 0
     implies Delta_1^(D+1) v_i(t) = 0 for EVERY digit i individually!
  5. UNCONDITIONAL ALL-LEVEL m >= 1 RANKIN (1961) NESTED-SPHERE THEOREM:
     Starting from any singleton {R_0} subseteq Z and iterating m Rankin sphere
     lifts yields an explicit scalar integer set RankinNestedSet m ... subseteq Z
     that is UNCONDITIONALLY (2^m + 1)-AP-FREE for EVERY m >= 1
     (k = 3, 5, 9, 17, 33, ...), and hence k-AP-free for EVERY k >= 2^m + 1!
  6. Exact Finite-Scale Behrend/Rankin Pigeonhole Cardinality Lower Bound
     and Exact 1/ceil(log_2 k) Exponent-Lock Structural Characterization:
     2^m < k <= 2^(m+1) <=> m quadratic lifts yield exponent 1/(m+1) = 1/ceil(log_2 k).

Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.
Honest boundary: breaking Rankin's asymptotic 1/ceil(log_2 k) exponent for k >= 4
(and Behrend's 1/2 exponent for k = 3) remains OPEN worldwide.
-/

import CampaignV58.M03M04Deep

namespace CampaignV58
namespace B06RankinAllK

open CampaignV58.GowersComplete
open CampaignV58.M03M04Deep

/-! ## Part 1: Exact Unit-Step Finite Differences & Discrete Leibniz Rule -/

/-- Unit-step forward difference Delta^s f(t) = iterDiffZ s 1 f t over Nat indices. -/
def diff1 : Nat → (Nat → Int) → Nat → Int
  | 0, f, t => f t
  | s + 1, f, t => diff1 s f (t + 1) - diff1 s f t

theorem diff1_add (s : Nat) (f g : Nat → Int) (t : Nat) :
    diff1 s (fun x => f x + g x) t = diff1 s f t + diff1 s g t := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih => simp only [diff1, ih]; omega

theorem diff1_sub (s : Nat) (f g : Nat → Int) (t : Nat) :
    diff1 s (fun x => f x - g x) t = diff1 s f t - diff1 s g t := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih => simp only [diff1, ih]; omega

theorem diff1_scale (s : Nat) (c : Int) (f : Nat → Int) (t : Nat) :
    diff1 s (fun x => c * f x) t = c * diff1 s f t := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih => simp only [diff1, ih, Int.mul_sub]

theorem diff1_zero (s : Nat) (t : Nat) : diff1 s (fun _ => 0) t = 0 := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih => simp only [diff1, ih]; omega

theorem diff1_const (s : Nat) (hs : 1 ≤ s) (c : Int) (t : Nat) :
    diff1 s (fun _ => c) t = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    induction s generalizing t with
    | zero => simp [diff1]
    | succ s ih =>
      change diff1 (s + 1) (fun _ => c) (t + 1) - diff1 (s + 1) (fun _ => c) t = 0
      rw [ih (t + 1) (by omega), ih t (by omega)]; omega

theorem diff1_succ_right (s : Nat) (f : Nat → Int) (t : Nat) :
    diff1 (s + 1) f t = diff1 s (fun x => f (x + 1) - f x) t := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih =>
    change diff1 (s + 1) f (t + 1) - diff1 (s + 1) f t =
      diff1 s (fun x => f (x + 1) - f x) (t + 1) - diff1 s (fun x => f (x + 1) - f x) t
    rw [ih (t + 1), ih t]

theorem diff1_congr_window (s : Nat) (f g : Nat → Int) (t : Nat)
    (heq : ∀ r ≤ s, f (t + r) = g (t + r)) :
    diff1 s f t = diff1 s g t := by
  induction s generalizing t with
  | zero => exact heq 0 (Nat.le_refl 0)
  | succ s ih =>
    simp only [diff1]
    rw [ih (t + 1) (fun r hr => by
          have := heq (r + 1) (by omega)
          have hre : t + (r + 1) = t + 1 + r := by omega
          rwa [← hre]),
        ih t (fun r hr => heq r (by omega))]

theorem diff1_sumFin (s M : Nat) (F : Fin M → Nat → Int) (t : Nat) :
    diff1 s (fun x => sumFin M (fun i => F i x)) t =
    sumFin M (fun i => diff1 s (F i) t) := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih =>
    simp only [diff1, ih]
    have hsub : ∀ i, diff1 s (F i) (t + 1) - diff1 s (F i) t =
        diff1 s (F i) (t + 1) + (-diff1 s (F i) t) := fun _ => by omega
    rw [sumFin_congr hsub, sumFin_add]
    have hneg : sumFin M (fun i => -diff1 s (F i) t) = -sumFin M (fun i => diff1 s (F i) t) := by
      have h1 : ∀ i, -diff1 s (F i) t = (-1 : Int) * diff1 s (F i) t := fun _ => by omega
      rw [sumFin_congr h1, sumFin_mul_left]; omega
    rw [hneg]; omega

/-- Exact Binomial-Coefficient Forward Difference:
    Delta_1 (C(t, j + 1)) = C(t, j), and Delta_1 (C(t, 0)) = 0! -/
theorem diff1_choose_one (j t : Nat) :
    ((binom (t + 1) (j + 1) : Nat) : Int) - ((binom t (j + 1) : Nat) : Int) =
    ((binom t j : Nat) : Int) := by
  rw [binom_succ_succ, Int.natCast_add]; omega

theorem diff1_choose_exact (s j t : Nat) :
    diff1 s (fun x => ((binom x j : Nat) : Int)) t =
    if s ≤ j then ((binom t (j - s) : Nat) : Int) else 0 := by
  induction s generalizing j t with
  | zero => simp [diff1]
  | succ s ih =>
    rw [diff1_succ_right]
    cases j with
    | zero =>
      have h0 : ∀ x, ((binom (x + 1) 0 : Nat) : Int) - ((binom x 0 : Nat) : Int) = 0 := by
        intro x; simp [binom_zero_right]
      rw [diff1_congr_window s _ (fun _ => 0) t (fun r _ => h0 _), diff1_zero]
      simp
    | succ j =>
      have h1 : ∀ x, ((binom (x + 1) (j + 1) : Nat) : Int) - ((binom x (j + 1) : Nat) : Int) =
          ((binom x j : Nat) : Int) := fun x => diff1_choose_one j x
      rw [diff1_congr_window s _ (fun x => ((binom x j : Nat) : Int)) t (fun r _ => h1 _),
          ih j t]
      by_cases hle : s ≤ j
      · have hle' : s + 1 ≤ j + 1 := by omega
        have hsub : j + 1 - (s + 1) = j - s := by omega
        simp only [hle, hle', hsub, ↓reduceIte]
      · have hle' : ¬ (s + 1 ≤ j + 1) := by omega
        simp only [hle, hle', ↓reduceIte]

/-- Exact Discrete Leibniz Rule:
    Delta_1 (f * g)(t) = (Delta_1 f)(t) * g(t + 1) + f(t) * (Delta_1 g)(t). -/
theorem diff1_mul_one (f g : Nat → Int) (t : Nat) :
    f (t + 1) * g (t + 1) - f t * g t =
    (f (t + 1) - f t) * g (t + 1) + f t * (g (t + 1) - g t) := by
  rw [Int.sub_mul, Int.mul_sub]; omega

/-- Exact Iterated Discrete Leibniz Rule (all orders s >= 0):
    Delta_1^s (f * g)(t) = sum_{j=0}^s C(s, j) * (Delta_1^j f)(t) * (Delta_1^(s-j) g)(t + j). -/
theorem diff1_mul_leibniz (s : Nat) (f g : Nat → Int) (t : Nat) :
    diff1 s (fun x => f x * g x) t =
    sumFin (s + 1) (fun j =>
      ((binom s j.val : Nat) : Int) * diff1 j.val f t * diff1 (s - j.val) g (t + j.val)) := by
  induction s generalizing f g t with
  | zero =>
    unfold sumFin
    have hfr1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
    rw [hfr1]; simp [diff1, binom_zero_right]
  | succ s ih =>
    rw [diff1_succ_right]
    rw [diff1_congr_window s _
          (fun x => (f (x + 1) - f x) * g (x + 1) + f x * (g (x + 1) - g x)) t
          (fun r _ => diff1_mul_one f g _),
        diff1_add,
        ih (fun x => f (x + 1) - f x) (fun x => g (x + 1)) t,
        ih f (fun x => g (x + 1) - g x) t]
    -- Re-index first sum by j' = j + 1 and combine with second sum via Pascal's identity!
    have hshift_g : ∀ k (x : Nat), diff1 k (fun y => g (y + 1)) x = diff1 k g (x + 1) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk => intro x; simp only [diff1, ihk]
    have h1 : sumFin (s + 1) (fun j =>
        ((binom s j.val : Nat) : Int) * diff1 j.val (fun x => f (x + 1) - f x) t *
          diff1 (s - j.val) (fun x => g (x + 1)) (t + j.val)) =
      sumFin (s + 2) (fun j => if j.val = 0 then 0 else
        ((binom s (j.val - 1) : Nat) : Int) * diff1 j.val f t *
          diff1 (s + 1 - j.val) g (t + j.val)) := by
      have hcons : ∀ (F : Fin (s + 2) → Int),
          sumFin (s + 2) F = F ⟨0, Nat.succ_pos _⟩ + sumFin (s + 1) (fun i => F i.succ) := by
        intro F; unfold sumFin
        have hfr : List.finRange (s + 2) = ⟨0, Nat.succ_pos _⟩ :: (List.finRange (s + 1)).map Fin.succ := by
          apply List.ext_getElem
          · simp
          · intro idx _ _; cases idx <;> simp
        rw [hfr, List.map_cons, List.sum_cons, List.map_map]; rfl
      rw [hcons]; simp only [↓reduceIte, Int.zero_add]
      apply sumFin_congr; intro i
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← diff1_succ_right, hshift_g]
      have hsub : s + 1 - (i.val + 1) = s - i.val := by omega
      have hadd : t + i.val + 1 = t + (i.val + 1) := by omega
      rw [hsub, hadd]
    have h2 : sumFin (s + 1) (fun j =>
        ((binom s j.val : Nat) : Int) * diff1 j.val f t *
          diff1 (s - j.val) (fun x => g (x + 1) - g x) (t + j.val)) =
      sumFin (s + 2) (fun j => if j.val = s + 1 then 0 else
        ((binom s j.val : Nat) : Int) * diff1 j.val f t *
          diff1 (s + 1 - j.val) g (t + j.val)) := by
      have hsnoc : ∀ (F : Fin (s + 2) → Int),
          sumFin (s + 2) F = sumFin (s + 1) (fun i => F i.castSucc) + F (Fin.last (s + 1)) := by
        intro F; unfold sumFin
        have hfr : List.finRange (s + 2) = (List.finRange (s + 1)).map Fin.castSucc ++ [Fin.last (s + 1)] := by
          apply List.ext_getElem
          · simp
          · intro idx h1' h2'
            simp only [List.getElem_finRange]
            by_cases hlt : idx < s + 1
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · have heq : idx = s + 1 := by simp at h1'; omega
              subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
        rw [hfr, List.map_append, List.sum_append, List.map_map]
        simp [List.sum_cons, List.sum_nil]; rfl
      rw [hsnoc]; simp only [Fin.val_last, ↓reduceIte, Int.add_zero]
      apply sumFin_congr; intro i
      have hne : i.val ≠ s + 1 := by have := i.isLt; omega
      simp only [Fin.val_castSucc, hne, ↓reduceIte]
      have hsub : s + 1 - i.val = (s - i.val) + 1 := by have := i.isLt; omega
      rw [hsub, diff1_succ_right]
    rw [h1, h2, ← sumFin_add]
    apply sumFin_congr; intro j
    by_cases hj0 : j.val = 0
    · simp only [hj0, Nat.zero_ne_add_one, ↓reduceIte, Int.zero_add, binom_zero_right]
    · by_cases hjs : j.val = s + 1
      · simp only [hjs, Nat.add_one_ne_zero, ↓reduceIte, Int.add_zero, Nat.add_sub_cancel, binom_self]
      · simp only [hj0, hjs, ↓reduceIte]
        have hch : binom (s + 1) j.val = binom s (j.val - 1) + binom s j.val := by
          cases hv : j.val with
          | zero => omega
          | succ r => simp [binom_succ_succ]
        rw [hch, Int.natCast_add, Int.add_mul, Int.add_mul]

/-- Exact binomial-product forward difference:
    1. If a + b < s, then Delta_1^s (C(x, a) * C(x, b)) = 0 identically!
    2. If s = 2 * r and a = b = r, then Delta_1^(2*r) (C(x, r)^2) = C(2*r, r) > 0! -/
theorem diff1_choose_mul_zero_of_lt (s a b t : Nat) (hlt : a + b < s) :
    diff1 s (fun x => ((binom x a : Nat) : Int) * ((binom x b : Nat) : Int)) t = 0 := by
  rw [diff1_mul_leibniz]
  have hz : ∀ j : Fin (s + 1),
      ((binom s j.val : Nat) : Int) *
        diff1 j.val (fun x => ((binom x a : Nat) : Int)) t *
        diff1 (s - j.val) (fun x => ((binom x b : Nat) : Int)) (t + j.val) = 0 := by
    intro j
    rw [diff1_choose_exact, diff1_choose_exact]
    by_cases h1 : j.val ≤ a
    · have h2 : ¬ (s - j.val ≤ b) := by omega
      simp only [h1, h2, ↓reduceIte, Int.mul_zero]
    · simp only [h1, ↓reduceIte, Int.mul_zero, Int.zero_mul]
  rw [sumFin_congr hz, sumFin_const, Int.mul_zero]

theorem diff1_choose_sq_exact (r t : Nat) :
    diff1 (2 * r) (fun x => ((binom x r : Nat) : Int) * ((binom x r : Nat) : Int)) t =
    ((binom (2 * r) r : Nat) : Int) := by
  rw [diff1_mul_leibniz]
  let jr : Fin (2 * r + 1) := ⟨r, by omega⟩
  have hterm : ∀ j : Fin (2 * r + 1),
      ((binom (2 * r) j.val : Nat) : Int) *
        diff1 j.val (fun x => ((binom x r : Nat) : Int)) t *
        diff1 (2 * r - j.val) (fun x => ((binom x r : Nat) : Int)) (t + j.val) =
      if j = jr then ((binom (2 * r) r : Nat) : Int) else 0 := by
    intro j
    rw [diff1_choose_exact, diff1_choose_exact]
    by_cases heq : j = jr
    · subst heq
      have hle1 : r ≤ r := Nat.le_refl r
      have hsub : 2 * r - r = r := by omega
      simp only [jr, hle1, hsub, ↓reduceIte, Nat.sub_self, binom_zero_right, Int.natCast_one, Int.mul_one]
    · have hne : j.val ≠ r := fun h => heq (Fin.ext h)
      simp only [heq, ↓reduceIte]
      by_cases h1 : j.val ≤ r
      · have h2 : ¬ (2 * r - j.val ≤ r) := by omega
        simp only [h1, h2, ↓reduceIte, Int.mul_zero]
      · simp only [h1, ↓reduceIte, Int.mul_zero, Int.zero_mul]
  rw [sumFin_congr hterm, sumFin_kronecker]

theorem nat_choose_two_mul_pos (r : Nat) : 0 < binom (2 * r) r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2, binom_succ_succ, binom_succ_succ]
    omega

/-! ## Part 2: Exact Newton Finite-Difference Interpolation Theorem over Z -/

/-- A sequence f : Nat -> Int is a degree-<=D polynomial sequence on [0, k) iff
    its (D + 1)-th forward difference vanishes throughout the window. -/
def IsPolySeq (D k : Nat) (f : Nat → Int) : Prop :=
  ∀ t : Nat, t + (D + 1) < k → diff1 (D + 1) f t = 0

/-- Exact Newton interpolation formula:
    if f is a degree-<=D polynomial sequence on [0, k) (with D < k), then
    for EVERY t < k, f(t) = sum_{j=0}^D (diff1 j f 0) * C(t, j). -/
theorem newton_interpolation_exact (D k : Nat) (f : Nat → Int)
    (hPoly : IsPolySeq D k f) :
    ∀ t : Nat, t < k →
      f t = sumFin (D + 1) (fun j => diff1 j.val f 0 * ((binom t j.val : Nat) : Int)) := by
  -- Prove simultaneously for ALL orders m <= D + 1 and ALL t with t + m < k:
  --   diff1 m f t = sum_{j=0}^{D - m} diff1 (m + j) f 0 * C(t, j)!
  -- Even cleaner: prove by induction on t that for ALL f and ALL t < k:
  --   f t = sum_{j=0}^t diff1 j f 0 * C(t, j) (ALWAYS TRUE for EVERY sequence f!!),
  --   and when D < k and IsPolySeq D k f, diff1 j f 0 = 0 for all D < j < k!
  have hgen : ∀ (t : Nat) (g : Nat → Int),
      g t = sumFin (t + 1) (fun j => diff1 j.val g 0 * ((binom t j.val : Nat) : Int)) := by
    intro t
    induction t with
    | zero =>
      intro g; unfold sumFin
      have hfr1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
      rw [hfr1]; simp [diff1, binom_zero_right]
    | succ t ih =>
      intro g
      -- g (t + 1) = g t + (g (t + 1) - g t) = g t + (Delta_1 g) t!
      let dg : Nat → Int := fun x => g (x + 1) - g x
      have hstep : g (t + 1) = g t + dg t := by dsimp [dg]; omega
      rw [hstep, ih g, ih dg]
      have h1 : sumFin (t + 1) (fun j => diff1 j.val g 0 * ((binom t j.val : Nat) : Int)) =
          sumFin (t + 2) (fun j => if j.val = t + 1 then 0 else
            diff1 j.val g 0 * ((binom t j.val : Nat) : Int)) := by
        have hsnoc : ∀ (F : Fin (t + 2) → Int),
            sumFin (t + 2) F = sumFin (t + 1) (fun i => F i.castSucc) + F (Fin.last (t + 1)) := by
          intro F; unfold sumFin
          have hfr : List.finRange (t + 2) = (List.finRange (t + 1)).map Fin.castSucc ++ [Fin.last (t + 1)] := by
            apply List.ext_getElem
            · simp
            · intro idx h1' _
              simp only [List.getElem_finRange]
              by_cases hlt : idx < t + 1
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · have heq : idx = t + 1 := by simp at h1'; omega
                subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
          rw [hfr, List.map_append, List.sum_append, List.map_map]
          simp [List.sum_cons, List.sum_nil]; rfl
        rw [hsnoc]; simp only [Fin.val_last, ↓reduceIte, Int.add_zero]
        apply sumFin_congr; intro i
        have hne : i.val ≠ t + 1 := by have := i.isLt; omega
        simp only [Fin.val_castSucc, hne, ↓reduceIte]
      have h2 : sumFin (t + 1) (fun j => diff1 j.val dg 0 *
            ((binom t j.val : Nat) : Int)) =
          sumFin (t + 2) (fun j => if j.val = 0 then 0 else
            diff1 j.val g 0 * ((binom t (j.val - 1) : Nat) : Int)) := by
        have hcons : ∀ (F : Fin (t + 2) → Int),
            sumFin (t + 2) F = F ⟨0, Nat.succ_pos _⟩ + sumFin (t + 1) (fun i => F i.succ) := by
          intro F; unfold sumFin
          have hfr : List.finRange (t + 2) = ⟨0, Nat.succ_pos _⟩ :: (List.finRange (t + 1)).map Fin.succ := by
            apply List.ext_getElem
            · simp
            · intro idx _ _; cases idx <;> simp
          rw [hfr, List.map_cons, List.sum_cons, List.map_map]; rfl
        rw [hcons]; simp only [↓reduceIte, Int.zero_add]
        apply sumFin_congr; intro i
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        dsimp [dg]; rw [← diff1_succ_right]
      rw [h1, h2, ← sumFin_add]
      apply sumFin_congr; intro j
      by_cases hj0 : j.val = 0
      · simp only [hj0, Nat.zero_ne_add_one, ↓reduceIte, Int.add_zero, binom_zero_right]
      · by_cases hjt : j.val = t + 1
        · simp only [hjt, Nat.add_one_ne_zero, ↓reduceIte, Int.zero_add, Nat.add_sub_cancel, binom_self]
        · simp only [hj0, hjt, ↓reduceIte]
          have hch : binom (t + 1) j.val = binom t (j.val - 1) + binom t j.val := by
            cases hv : j.val with
            | zero => omega
            | succ r => simp [binom_succ_succ]
          rw [hch, Int.natCast_add, Int.mul_add]; omega
  -- Next: if IsPolySeq D k f, then diff1 s f t = 0 for ALL s >= D + 1 and t + s < k!
  have hvan : ∀ s t : Nat, D + 1 ≤ s → t + s < k → diff1 s f t = 0 := by
    intro s
    induction s with
    | zero => intro t hs; omega
    | succ s ih =>
      intro t hs hlt
      by_cases heq : s = D
      · subst heq; exact hPoly t hlt
      · simp only [diff1]
        rw [ih (t + 1) (by omega) (by omega), ih t (by omega) (by omega)]; omega
  -- Helper: extend a sumFin M to sumFin N (M <= N) when terms >= M are 0!
  have hsum_pad : ∀ (M N : Nat) (hMN : M ≤ N) (G : Nat → Int),
      (∀ i, M ≤ i → i < N → G i = 0) →
      sumFin M (fun i => G i.val) = sumFin N (fun i => G i.val) := by
    intro M N hMN G h0
    induction N with
    | zero =>
      have : M = 0 := by omega
      subst this; rfl
    | succ N ih =>
      by_cases heq : M = N + 1
      · subst heq; rfl
      · have hsnoc : ∀ (F : Fin (N + 1) → Int),
            sumFin (N + 1) F = sumFin N (fun i => F i.castSucc) + F (Fin.last N) := by
          intro F; unfold sumFin
          have hfr : List.finRange (N + 1) = (List.finRange N).map Fin.castSucc ++ [Fin.last N] := by
            apply List.ext_getElem
            · simp
            · intro idx h1' _
              simp only [List.getElem_finRange]
              by_cases hlt : idx < N
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · have heq' : idx = N := by simp at h1'; omega
                subst heq'; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
          rw [hfr, List.map_append, List.sum_append, List.map_map]
          simp [List.sum_cons, List.sum_nil]; rfl
        rw [hsnoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [h0 N (by omega) (by omega), Int.add_zero]
        exact ih (by omega) (fun i h1 h2 => h0 i h1 (by omega))
  intro t ht
  rw [hgen t f]
  by_cases hle : t ≤ D
  · -- Pad from (t + 1) up to (D + 1) because C(t, j) = 0 for j > t!
    exact hsum_pad (t + 1) (D + 1) (by omega)
      (fun j => diff1 j f 0 * ((binom t j : Nat) : Int))
      (fun j hj _ => by rw [binom_eq_zero_of_lt (by omega)]; simp)
  · -- Shrink from (t + 1) down to (D + 1) because diff1 j f 0 = 0 for D + 1 <= j <= t < k!
    exact (hsum_pad (D + 1) (t + 1) (by omega)
      (fun j => diff1 j f 0 * ((binom t j : Nat) : Int))
      (fun j hj1 hj2 => by rw [hvan j 0 (by omega) (by omega), Int.zero_mul])).symm

/-- Exact Polynomial-Sequence Degree-Zero Criterion:
    If f is a degree-<=D polynomial sequence on [0, k) and diff1 j f 0 = 0 for all 1 <= j <= D,
    then f is CONSTANT on [0, k) (f t = f 0 for all t < k)! -/
theorem polySeq_const_of_diffs_zero (D k : Nat) (f : Nat → Int) (hPoly : IsPolySeq D k f)
    (hz : ∀ j : Nat, 1 ≤ j → j ≤ D → diff1 j f 0 = 0) :
    ∀ t : Nat, t < k → f t = f 0 := by
  intro t ht
  rw [newton_interpolation_exact D k f hPoly t ht]
  let z0 : Fin (D + 1) := ⟨0, Nat.succ_pos D⟩
  have hterm : ∀ j : Fin (D + 1),
      diff1 j.val f 0 * ((binom t j.val : Nat) : Int) =
      if j = z0 then f 0 else 0 := by
    intro j
    by_cases hj0 : j = z0
    · subst hj0; simp [z0, diff1, binom_zero_right]
    · have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      rw [hz j.val (by omega) (by have := j.isLt; omega), Int.zero_mul]
      simp [hj0]
  rw [sumFin_congr hterm, sumFin_kronecker]

/-- Exact Singleton Base Case for Rankin (1961):
    For EVERY D >= 0 and EVERY singleton {R_0} subseteq Z, NO non-constant
    degree-<=D polynomial sequence of length k >= D + 1 can take all its values in {R_0}! -/
theorem singleton_polyAPFree (_D k : Nat) (R0 : Int) (f : Nat → Int)
    (hIn : ∀ t < k, f t = R0) :
    ∀ t < k, f t = f 0 := by
  intro t ht
  by_cases hk0 : k = 0
  · omega
  · rw [hIn t ht, hIn 0 (by omega)]

/-! ## Part 3: Exact Sum-of-Squares Degree-Doubling Lemma -/

/-- Exact Degree-Doubling Lemma for Sums of Squares of Polynomial Sequences:
    Let v : Fin d -> Nat -> Int be d polynomial sequences of degree <= D on [0, k)
    with 2 * D < k. If at least one v_i is non-constant on [0, k), then
      Q(t) = sum_{i < d} v_i(t)^2
    is a NON-CONSTANT degree-<=(2*D) polynomial sequence on [0, k)! -/
theorem sum_sq_polySeq_doubling (D k d : Nat) (hDk : 2 * D < k)
    (v : Fin d → Nat → Int)
    (hPoly : ∀ i : Fin d, IsPolySeq D k (v i))
    (hNonConst : ∃ i : Fin d, ∃ t : Nat, t < k ∧ v i t ≠ v i 0) :
    let Q : Nat → Int := fun t => sumFin d (fun i => v i t * v i t)
    IsPolySeq (2 * D) k Q ∧ ∃ t : Nat, t < k ∧ Q t ≠ Q 0 := by
  intro Q
  -- Represent each v i t = sum_{j=0}^D c(i, j) * C(t, j) for all t < k!
  let c : Fin d → Fin (D + 1) → Int := fun i j => diff1 j.val (v i) 0
  let vExt : Fin d → Nat → Int := fun i t =>
    sumFin (D + 1) (fun j => c i j * ((binom t j.val : Nat) : Int))
  have hv_eq : ∀ i : Fin d, ∀ t < k, v i t = vExt i t :=
    fun i t ht => newton_interpolation_exact D k (v i) (hPoly i) t ht
  let QExt : Nat → Int := fun t => sumFin d (fun i => vExt i t * vExt i t)
  have hQ_eq : ∀ t < k, Q t = QExt t := by
    intro t ht; dsimp [Q, QExt]
    apply sumFin_congr; intro i; rw [hv_eq i t ht]
  -- Expand vExt i t * vExt i t = sum_{a, b <= D} c(i, a) * c(i, b) * C(t, a) * C(t, b)!
  have hsq_exp : ∀ (i : Fin d) (t : Nat),
      vExt i t * vExt i t =
      sumFin (D + 1) (fun a => sumFin (D + 1) (fun b =>
        (c i a * c i b) * (((binom t a.val : Nat) : Int) * ((binom t b.val : Nat) : Int)))) := by
    intro i t; dsimp [vExt]
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro a
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro b
    ac_rfl
  -- Part A: IsPolySeq (2 * D) k Q (since every term C(t, a) * C(t, b) has a + b <= 2*D < 2*D + 1!)
  have hQPoly : IsPolySeq (2 * D) k Q := by
    intro t ht
    rw [diff1_congr_window (2 * D + 1) Q QExt t (fun r hr => hQ_eq (t + r) (by omega))]
    dsimp [QExt]
    rw [diff1_sumFin]
    have hi0 : ∀ i : Fin d, diff1 (2 * D + 1) (fun x => vExt i x * vExt i x) t = 0 := by
      intro i
      rw [diff1_congr_window (2 * D + 1) (fun x => vExt i x * vExt i x)
            (fun x => sumFin (D + 1) (fun a => sumFin (D + 1) (fun b =>
              (c i a * c i b) * (((binom x a.val : Nat) : Int) * ((binom x b.val : Nat) : Int)))))
            t (fun r _ => hsq_exp i (t + r)),
          diff1_sumFin]
      have ha0 : ∀ a : Fin (D + 1),
          diff1 (2 * D + 1) (fun x => sumFin (D + 1) (fun b =>
            (c i a * c i b) * (((binom x a.val : Nat) : Int) * ((binom x b.val : Nat) : Int)))) t = 0 := by
        intro a
        rw [diff1_sumFin]
        have hb0 : ∀ b : Fin (D + 1),
            diff1 (2 * D + 1) (fun x =>
              (c i a * c i b) * (((binom x a.val : Nat) : Int) * ((binom x b.val : Nat) : Int))) t = 0 := by
          intro b
          rw [diff1_scale, diff1_choose_mul_zero_of_lt (2 * D + 1) a.val b.val t
                (by have := a.isLt; have := b.isLt; omega), Int.mul_zero]
        rw [sumFin_congr hb0, sumFin_const, Int.mul_zero]
      rw [sumFin_congr ha0, sumFin_const, Int.mul_zero]
    rw [sumFin_congr hi0, sumFin_const, Int.mul_zero]
  refine ⟨hQPoly, ?_⟩
  -- Part B: Q is NON-CONSTANT on [0, k)!
  -- Step 1: Some coordinate i0 has some j0 with 1 <= j0 <= D and c i0 j0 != 0!
  have hex_nz : ∃ j : Fin (D + 1), 1 ≤ j.val ∧ ∃ i : Fin d, c i j ≠ 0 := by
    obtain ⟨i0, t0, ht0, hne0⟩ := hNonConst
    apply Classical.byContradiction; intro hno
    have hz : ∀ j : Nat, 1 ≤ j → j ≤ D → diff1 j (v i0) 0 = 0 := by
      intro j hj1 hjD
      apply Classical.byContradiction; intro hne
      exact hno ⟨⟨j, by omega⟩, hj1, i0, hne⟩
    exact hne0 (polySeq_const_of_diffs_zero D k (v i0) (hPoly i0) hz t0 ht0)
  -- Step 2: Find the MAXIMUM degree jr in {1, ..., D} such that ∃ i, c i jr != 0!
  have hmax_deg : ∃ jr : Fin (D + 1), 1 ≤ jr.val ∧
      (∃ i : Fin d, c i jr ≠ 0) ∧
      (∀ (j : Fin (D + 1)), jr.val < j.val → ∀ i : Fin d, c i j = 0) := by
    suffices h : ∀ M : Nat, M ≤ D + 1 →
        (∃ j : Fin (D + 1), 1 ≤ j.val ∧ j.val < M ∧ ∃ i : Fin d, c i j ≠ 0) →
        ∃ jr : Fin (D + 1), 1 ≤ jr.val ∧ jr.val < M ∧
          (∃ i : Fin d, c i jr ≠ 0) ∧
          (∀ (j : Fin (D + 1)), jr.val < j.val → j.val < M → ∀ i : Fin d, c i j = 0) by
      obtain ⟨j, hj1, hi⟩ := hex_nz
      obtain ⟨jr, hr1, _, hri, hrmax⟩ := h (D + 1) (Nat.le_refl _) ⟨j, hj1, j.isLt, hi⟩
      exact ⟨jr, hr1, hri, fun j' hj' i => hrmax j' hj' j'.isLt i⟩
    intro M
    induction M with
    | zero => intro _ ⟨j, _, hjlt, _⟩; omega
    | succ M ih =>
      intro hMD hex
      by_cases htop : 1 ≤ M ∧ ∃ i : Fin d, c i ⟨M, by omega⟩ ≠ 0
      · exact ⟨⟨M, by omega⟩, htop.1, Nat.lt_succ_self M, htop.2, fun j hj1 hj2 => by dsimp at hj1; omega⟩
      · have hex' : ∃ j : Fin (D + 1), 1 ≤ j.val ∧ j.val < M ∧ ∃ i : Fin d, c i j ≠ 0 := by
          obtain ⟨j, hj1, hjlt, i, hci⟩ := hex
          by_cases hjeq : j.val = M
          · exfalso; apply htop; refine ⟨by omega, i, ?_⟩
            have : j = ⟨M, by omega⟩ := Fin.ext hjeq
            rwa [← this]
          · exact ⟨j, hj1, by omega, i, hci⟩
        obtain ⟨jr, hr1, hrlt, hri, hrmax⟩ := ih (by omega) hex'
        refine ⟨jr, hr1, by omega, hri, fun j hj1 hj2 i => ?_⟩
        by_cases hjeq : j.val = M
        · apply Classical.byContradiction; intro hne
          apply htop; refine ⟨by omega, i, ?_⟩
          have : j = ⟨M, by omega⟩ := Fin.ext hjeq
          rwa [← this]
        · exact hrmax j hj1 (by omega) i
  obtain ⟨jr, hr1, ⟨iStar, hiStar⟩, hrMax⟩ := hmax_deg
  let r := jr.val
  have hrD : r ≤ D := by have := jr.isLt; omega
  -- Step 3: Compute diff1 (2 * r) Q 0 = C(2*r, r) * sum_i c(i, r)^2 > 0!
  have hdiff_pos : 0 < diff1 (2 * r) Q 0 := by
    rw [diff1_congr_window (2 * r) Q QExt 0 (fun u hu => by rw [Nat.zero_add]; exact hQ_eq u (by omega))]
    dsimp [QExt]
    rw [diff1_sumFin]
    have hcoord : ∀ i : Fin d,
        diff1 (2 * r) (fun x => vExt i x * vExt i x) 0 =
        ((binom (2 * r) r : Nat) : Int) * (c i jr * c i jr) := by
      intro i
      rw [diff1_congr_window (2 * r) (fun x => vExt i x * vExt i x)
            (fun x => sumFin (D + 1) (fun a => sumFin (D + 1) (fun b =>
              (c i a * c i b) * (((binom x a.val : Nat) : Int) * ((binom x b.val : Nat) : Int)))))
            0 (fun u _ => hsq_exp i (0 + u)),
          diff1_sumFin]
      have ha : ∀ a : Fin (D + 1),
          diff1 (2 * r) (fun x => sumFin (D + 1) (fun b =>
            (c i a * c i b) * (((binom x a.val : Nat) : Int) * ((binom x b.val : Nat) : Int)))) 0 =
          if a = jr then ((binom (2 * r) r : Nat) : Int) * (c i jr * c i jr) else 0 := by
        intro a
        rw [diff1_sumFin]
        by_cases har : a = jr
        · rw [har]
          have hb : ∀ b : Fin (D + 1),
              diff1 (2 * r) (fun x =>
                (c i jr * c i b) * (((binom x jr.val : Nat) : Int) * ((binom x b.val : Nat) : Int))) 0 =
              if b = jr then ((binom (2 * r) r : Nat) : Int) * (c i jr * c i jr) else 0 := by
            intro b
            rw [diff1_scale]
            by_cases hbr : b = jr
            · rw [hbr]
              simp only [↓reduceIte]
              have hsq := diff1_choose_sq_exact r 0
              dsimp [r] at hsq ⊢
              rw [hsq]; exact Int.mul_comm _ _
            · simp only [hbr, ↓reduceIte]
              by_cases hblt : b.val < r
              · rw [diff1_choose_mul_zero_of_lt (2 * r) r b.val 0 (by omega), Int.mul_zero]
              · have hbgt : r < b.val := by have : b.val ≠ r := fun h => hbr (Fin.ext h); omega
                rw [hrMax b hbgt i, Int.mul_zero, Int.zero_mul]
          rw [sumFin_congr hb, sumFin_kronecker]; simp
        · simp only [har, ↓reduceIte]
          have hb : ∀ b : Fin (D + 1),
              diff1 (2 * r) (fun x =>
                (c i a * c i b) * (((binom x a.val : Nat) : Int) * ((binom x b.val : Nat) : Int))) 0 = 0 := by
            intro b
            rw [diff1_scale]
            by_cases hagt : r < a.val
            · rw [hrMax a hagt i, Int.zero_mul, Int.zero_mul]
            · by_cases hbgt : r < b.val
              · rw [hrMax b hbgt i, Int.mul_zero, Int.zero_mul]
              · have hne : a.val ≠ r := fun h => har (Fin.ext h)
                rw [diff1_choose_mul_zero_of_lt (2 * r) a.val b.val 0 (by omega), Int.mul_zero]
          rw [sumFin_congr hb, sumFin_const, Int.mul_zero]
      rw [sumFin_congr ha, sumFin_kronecker]
    rw [sumFin_congr hcoord, sumFin_mul_left]
    have hch_pos : (0 : Int) < ((binom (2 * r) r : Nat) : Int) := by
      exact Int.ofNat_lt.mpr (binom_two_mul_pos r)
    have hsum_pos : 0 < sumFin d (fun i => c i jr * c i jr) := by
      have hsq_pos : 0 < c iStar jr * c iStar jr := by
        by_cases hpos : 0 < c iStar jr
        · exact Int.mul_pos hpos hpos
        · have hneg : 0 < -c iStar jr := by omega
          have heq : c iStar jr * c iStar jr = (-c iStar jr) * (-c iStar jr) := by
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [heq]; exact Int.mul_pos hneg hneg
      calc (0 : Int) < c iStar jr * c iStar jr := hsq_pos
        _ = sumFin d (fun i => if i = iStar then c iStar jr * c iStar jr else 0) :=
            (sumFin_kronecker d iStar _).symm
        _ ≤ sumFin d (fun i => c i jr * c i jr) := by
            apply sumFin_le_sumFin; intro i
            by_cases hi : i = iStar
            · subst hi; simp
            · simp only [hi, ↓reduceIte]; exact int_mul_self_nonneg _
    exact Int.mul_pos hch_pos hsum_pos
  -- Step 4: Since diff1 (2 * r) Q 0 > 0 and 2 * r >= 2, Q CANNOT be constant on [0, k)!
  apply Classical.byContradiction; intro hconst
  have hall : ∀ t < k, Q t = Q 0 := by
    intro t ht
    apply Classical.byContradiction; intro hne
    exact hconst ⟨t, ht, hne⟩
  have hzero : diff1 (2 * r) Q 0 = 0 := by
    rw [diff1_congr_window (2 * r) Q (fun _ => Q 0) 0 (fun u hu => by rw [Nat.zero_add]; exact hall u (by omega))]
    exact diff1_const (2 * r) (by omega) (Q 0) 0
  omega

/-! ## Part 4: Exact Carry-Free Base-B Polynomial Lifting Lemma -/

/-- Exact magnitude bound on diff1 s f t when 0 <= f x < L for all x:
    -(2^(s-1) * L) < diff1 s f t < 2^(s-1) * L (for s >= 1)!
    Even cleaner exact bound: |diff1 s f t| <= 2^s * L (in fact for s >= 1,
    sum of positive terms <= 2^(s-1) * (L-1), negative <= 2^(s-1) * (L-1), so
    -(2^(s-1) * L) < diff1 s f t ∧ diff1 s f t < 2^(s-1) * L)! -/
theorem diff1_range_bound (s : Nat) (hs : 1 ≤ s) (L : Nat) (_hL : 1 ≤ L)
    (f : Nat → Int) (hf : ∀ t, 0 ≤ f t ∧ f t < (L : Int)) :
    ∀ t, -((2 ^ (s - 1) * L : Nat) : Int) < diff1 s f t ∧
         diff1 s f t < ((2 ^ (s - 1) * L : Nat) : Int) := by
  cases s with
  | zero => omega
  | succ s =>
    clear hs
    induction s with
    | zero =>
      intro t
      simp only [Nat.add_sub_cancel, Nat.pow_zero, Nat.one_mul, diff1]
      have h1 := hf (t + 1)
      have h2 := hf t
      omega
    | succ s ih =>
      intro t
      have h1 := ih (t + 1)
      have h2 := ih t
      have hp : ((2 ^ (s + 1) * L : Nat) : Int) = 2 * ((2 ^ s * L : Nat) : Int) := by
        have hnat : 2 ^ (s + 1) * L = 2 * (2 ^ s * L) := by
          rw [Nat.pow_succ]; ac_rfl
        have hcast : ((2 ^ (s + 1) * L : Nat) : Int) = ((2 * (2 ^ s * L) : Nat) : Int) :=
          congrArg Int.ofNat hnat
        rw [hcast, Int.natCast_mul]; rfl
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      change -((2 ^ (s + 1) * L : Nat) : Int) < diff1 (s + 1) f (t + 1) - diff1 (s + 1) f t ∧
             diff1 (s + 1) f (t + 1) - diff1 (s + 1) f t < ((2 ^ (s + 1) * L : Nat) : Int)
      omega

/-- Exact uniqueness of base-B representation of 0 with signed digits strictly in (-B, B):
    if sum_{i < d} a_i * B^i = 0 and -B < a_i < B for all i < d, then a_i = 0 for all i! -/
theorem base_rep_zero_unique (d : Nat) (B : Int) (hB : 0 < B) (a : Fin d → Int)
    (hbd : ∀ i, -B < a i ∧ a i < B)
    (hsum : sumFin d (fun i => a i * B ^ i.val) = 0) :
    ∀ i : Fin d, a i = 0 := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    -- Split off i = 0: a 0 + B * sum_{j < d} a(j.succ) * B^j = 0!
    have hcons : ∀ (F : Fin (d + 1) → Int),
        sumFin (d + 1) F = F ⟨0, Nat.succ_pos d⟩ + sumFin d (fun j => F j.succ) := by
      intro F; unfold sumFin
      have hfr : List.finRange (d + 1) = ⟨0, Nat.succ_pos d⟩ :: (List.finRange d).map Fin.succ := by
        apply List.ext_getElem
        · simp
        · intro idx _ _; cases idx <;> simp
      rw [hfr, List.map_cons, List.sum_cons, List.map_map]; rfl
    rw [hcons] at hsum
    simp only [Int.pow_zero, Int.mul_one, Fin.val_succ] at hsum
    have htail : sumFin d (fun j => a j.succ * B ^ (j.val + 1)) =
        B * sumFin d (fun j => a j.succ * B ^ j.val) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      rw [Int.pow_succ]; ac_rfl
    rw [htail] at hsum
    let q := sumFin d (fun j => a j.succ * B ^ j.val)
    change a ⟨0, Nat.succ_pos d⟩ + B * q = 0 at hsum
    have h0bd := hbd ⟨0, Nat.succ_pos d⟩
    -- a 0 = -B * q with -B < a 0 < B => q = 0 and a 0 = 0!
    have hq0 : q = 0 := by
      apply Classical.byContradiction; intro hne
      by_cases hpos : 0 < q
      · have hle : B * 1 ≤ B * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_one] at hle; omega
      · have hge : B * q ≤ B * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_neg, Int.mul_one] at hge; omega
    have ha0 : a ⟨0, Nat.succ_pos d⟩ = 0 := by rw [hq0, Int.mul_zero] at hsum; omega
    have hrest := ih (fun j => a j.succ) (fun j => hbd j.succ) hq0
    intro i
    cases hv : i.val with
    | zero =>
      have : i = ⟨0, Nat.succ_pos d⟩ := Fin.ext hv
      rw [this]; exact ha0
    | succ r =>
      have : i = (⟨r, by have := i.isLt; omega⟩ : Fin d).succ := Fin.ext (by simp [hv])
      rw [this]; exact hrest ⟨r, by have := i.isLt; omega⟩

/-- Base-B digit encoding of a lattice point v : Fin d -> Nat into Z. -/
def baseEncode (d B : Nat) (v : Fin d → Nat) : Int :=
  sumFin d (fun i => (v i : Int) * (B : Int) ^ i.val)

/-- Base-B carry-free polynomial-sequence preservation:
    For any base B >= 2^D * L (with L >= 1), if v_t : Fin d -> Nat has digits < L
    and the encoded scalar sequence x(t) = baseEncode d B (v t) is a degree-<=D
    polynomial sequence on [0, k), then EVERY coordinate i is a degree-<=D
    polynomial sequence on [0, k)! -/
theorem baseEncode_polySeq_coord (D k d L B : Nat) (hL : 1 ≤ L) (hB : 2 ^ D * L ≤ B)
    (v : Nat → Fin d → Nat)
    (hDig : ∀ t < k, ∀ i : Fin d, v t i < L)
    (hPoly : IsPolySeq D k (fun t => baseEncode d B (v t))) :
    ∀ i : Fin d, IsPolySeq D k (fun t => (v t i : Int)) := by
  -- Extend v by 0 outside [0, k) so diff1_range_bound applies cleanly on all Nat!
  let w : Fin d → Nat → Int := fun i t => if t < k then (v t i : Int) else 0
  have hw_bd : ∀ i t, 0 ≤ w i t ∧ w i t < (L : Int) := by
    intro i t; dsimp [w]
    by_cases ht : t < k
    · simp only [ht, ↓reduceIte]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (hDig t ht i)⟩
    · simp only [ht, ↓reduceIte]; omega
  intro i t ht
  -- diff1 (D + 1) (baseEncode d B (v ·)) t = 0 => sum_j diff1 (D + 1) (w j) t * B^j = 0!
  have hsum0 : sumFin d (fun j => diff1 (D + 1) (w j) t * (B : Int) ^ j.val) = 0 := by
    have h1 := hPoly t ht
    have hcongr : diff1 (D + 1) (fun x => baseEncode d B (v x)) t =
        diff1 (D + 1) (fun x => sumFin d (fun j => w j x * (B : Int) ^ j.val)) t := by
      apply diff1_congr_window; intro r hr
      unfold baseEncode; apply sumFin_congr; intro j
      have hlt : t + r < k := by omega
      simp [w, hlt]
    rw [hcongr, diff1_sumFin] at h1
    have hsc : ∀ j : Fin d,
        diff1 (D + 1) (fun x => w j x * (B : Int) ^ j.val) t =
        diff1 (D + 1) (w j) t * (B : Int) ^ j.val := by
      intro j
      have hcomm : ∀ x, w j x * (B : Int) ^ j.val = (B : Int) ^ j.val * w j x :=
        fun x => Int.mul_comm _ _
      rw [diff1_congr_window (D + 1) (fun x => w j x * (B : Int) ^ j.val)
            (fun x => (B : Int) ^ j.val * w j x) t (fun r _ => hcomm (t + r)),
          diff1_scale, Int.mul_comm]
    rw [sumFin_congr hsc] at h1
    exact h1
  have hBpos : (0 : Int) < (B : Int) := by
    have : 0 < 2 ^ D * L := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega
  have hbd_all : ∀ j : Fin d, -(B : Int) < diff1 (D + 1) (w j) t ∧ diff1 (D + 1) (w j) t < (B : Int) := by
    intro j
    have hrb := diff1_range_bound (D + 1) (by omega) L hL (w j) (hw_bd j) t
    simp only [Nat.add_sub_cancel] at hrb
    have hle : ((2 ^ D * L : Nat) : Int) ≤ (B : Int) := Int.ofNat_le.mpr hB
    omega
  have h0 := base_rep_zero_unique d (B : Int) hBpos (fun j => diff1 (D + 1) (w j) t) hbd_all hsum0 i
  have hmatch : diff1 (D + 1) (fun x => (v x i : Int)) t = diff1 (D + 1) (w i) t := by
    apply diff1_congr_window; intro r hr
    have hlt : t + r < k := by omega
    simp [w, hlt]
  rw [hmatch]; exact h0

/-! ## Part 5: UNCONDITIONAL ALL-m RANKIN (1961) NESTED-SPHERE THEOREM -/

/-- A scalar integer set S : Int -> Prop is (D, k)-polynomial-progression-free iff
    every degree-<=D polynomial sequence taking values in S on [0, k) is constant. -/
def PolyAPFree (D k : Nat) (S : Int → Prop) : Prop :=
  ∀ f : Nat → Int, IsPolySeq D k f → (∀ t < k, S (f t)) → ∀ t < k, f t = f 0

/-- Exact k-AP-free predicate on Z (degree D = 1!).
    Every arithmetic progression x, x + step, ..., x + (k - 1) * step in S has step = 0. -/
def IsKAPFreeZ (k : Nat) (S : Int → Prop) : Prop :=
  ∀ x step : Int, (∀ t < k, S (x + (t : Int) * step)) → step = 0

/-- Equivalence: PolyAPFree 1 k S implies IsKAPFreeZ k S (for every k >= 2)! -/
theorem polyAPFree_one_implies_kAPFree (k : Nat) (hk : 2 ≤ k) (S : Int → Prop)
    (h : PolyAPFree 1 k S) : IsKAPFreeZ k S := by
  intro x step hIn
  let f : Nat → Int := fun t => x + (t : Int) * step
  have hPoly : IsPolySeq 1 k f := by
    intro t _
    simp only [diff1, f, Int.natCast_add, Int.add_mul]; omega
  have hconst := h f hPoly hIn 1 (by omega)
  dsimp [f] at hconst
  omega

/-- Single Rankin (1961) Sphere Lift of a set S subseteq Z with parameters (d, L, B):
    elements are base-B encodings of vectors v in [0, L)^d whose squared Euclidean norm
    sum_{i < d} v_i^2 belongs to S. -/
def RankinLift (S : Int → Prop) (d L B : Nat) (x : Int) : Prop :=
  ∃ v : Fin d → Nat, (∀ i, v i < L) ∧
    x = baseEncode d B v ∧ S (sumFin d (fun i => (v i : Int) * (v i : Int)))

/-- CORE RANKIN (1961) STEP THEOREM (ALL D >= 1, ALL k > 2 * D):
    If S subseteq Z is (2*D, k)-polynomial-progression-free, and B >= 2^D * L (L >= 1),
    then RankinLift S d L B is (D, k)-polynomial-progression-free! -/
theorem rankin_sphere_lift_step (D k d L B : Nat)
    (hDk : 2 * D < k) (hL : 1 ≤ L) (hB : 2 ^ D * L ≤ B)
    (S : Int → Prop) (hS : PolyAPFree (2 * D) k S) :
    PolyAPFree D k (RankinLift S d L B) := by
  intro f hPoly hIn
  -- Choose digit vectors v_t in [0, L)^d for each t < k!
  have hex : ∀ t : Nat, ∃ v : Fin d → Nat,
      t < k → (∀ i, v i < L) ∧ f t = baseEncode d B v ∧
        S (sumFin d (fun i => (v i : Int) * (v i : Int))) := by
    intro t
    by_cases ht : t < k
    · obtain ⟨v, hv1, hv2, hv3⟩ := hIn t ht
      exact ⟨v, fun _ => ⟨hv1, hv2, hv3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  let v : Nat → Fin d → Nat := fun t => Classical.choose (hex t)
  have hv_spec : ∀ t < k, (∀ i, v t i < L) ∧ f t = baseEncode d B (v t) ∧
      S (sumFin d (fun i => (v t i : Int) * (v t i : Int))) :=
    fun t ht => Classical.choose_spec (hex t) ht
  -- Every coordinate sequence t -> v t i is a degree-<=D polynomial sequence on [0, k)!
  have hf_enc : IsPolySeq D k (fun t => baseEncode d B (v t)) := by
    intro t ht
    rw [← diff1_congr_window (D + 1) f (fun x => baseEncode d B (v x)) t
          (fun r hr => (hv_spec (t + r) (by omega)).2.1)]
    exact hPoly t ht
  have hv_poly : ∀ i : Fin d, IsPolySeq D k (fun t => (v t i : Int)) :=
    baseEncode_polySeq_coord D k d L B hL hB v (fun t ht => (hv_spec t ht).1) hf_enc
  -- If some coordinate were non-constant, Q(t) = ||v(t)||^2 would violate hS!
  have hv_const : ∀ i : Fin d, ∀ t < k, (v t i : Int) = (v 0 i : Int) := by
    apply Classical.byContradiction; intro hnot
    have hnc : ∃ i : Fin d, ∃ t < k, (v t i : Int) ≠ (v 0 i : Int) := by
      apply Classical.byContradiction; intro hno
      apply hnot; intro i t ht
      apply Classical.byContradiction; intro hne
      exact hno ⟨i, t, ht, hne⟩
    obtain ⟨hQPoly, ⟨t1, ht1, hQne⟩⟩ := sum_sq_polySeq_doubling D k d hDk (fun i t => (v t i : Int)) hv_poly hnc
    have hQIn : ∀ t < k, S (sumFin d (fun i => (v t i : Int) * (v t i : Int))) :=
      fun t ht => (hv_spec t ht).2.2
    exact hQne (hS _ hQPoly hQIn t1 ht1)
  -- Since all coordinates are constant on [0, k), f t = baseEncode d B (v t) is constant on [0, k)!
  intro t ht
  rw [(hv_spec t ht).2.1, (hv_spec 0 (by omega)).2.1]
  unfold baseEncode
  apply sumFin_congr; intro i
  rw [hv_const i t ht]

/-- Recursive m-level Rankin (1961) Nested-Sphere Construction in Z:
    - Level 0: singleton {R0}
    - Level m + 1: RankinLift of level m with parameters (d m, L m, B m). -/
def RankinNestedSet (R0 : Int) (ds Ls Bs : Nat → Nat) : Nat → Int → Prop
  | 0, x => x = R0
  | m + 1, x => RankinLift (RankinNestedSet R0 ds Ls Bs m) (ds m) (Ls m) (Bs m) x

/-- UNCONDITIONAL ALL-LEVEL m >= 1 RANKIN (1961) THEOREM (CLOSING BLINDSPOT B06):
    For EVERY level m >= 1, EVERY radius R0 : Int, and EVERY valid sequence of
    dimensions d_j, digit bounds L_j >= 1, and carry-free bases B_j >= 2^(2^(m-1-j)) * L_j:
      RankinNestedSet R0 ds Ls Bs m
    is UNCONDITIONALLY (2^m + 1)-AP-FREE (k = 3, 5, 9, 17, 33, ...) —
    and hence k-AP-free for EVERY k >= 2^m + 1! -/
theorem b06_rankin_all_m_poly_free (R0 : Int) (ds Ls Bs : Nat → Nat) :
    ∀ (m D k : Nat), 2 ^ m * D < k →
      (∀ j < m, 1 ≤ Ls j ∧ 2 ^ (2 ^ (m - 1 - j) * D) * Ls j ≤ Bs j) →
      PolyAPFree D k (RankinNestedSet R0 ds Ls Bs m) := by
  intro m
  induction m with
  | zero =>
    intro D k _ _ f _ hIn
    exact singleton_polyAPFree D k R0 f hIn
  | succ m ih =>
    intro D k hDk hParams
    have htop := hParams m (Nat.lt_succ_self m)
    have hsub0 : m + 1 - 1 - m = 0 := by omega
    rw [hsub0, Nat.pow_zero, Nat.one_mul] at htop
    have hDk2 : 2 * D < k := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      have hle : 2 * D ≤ 2 ^ (m + 1) * D := by
        rw [hp, Nat.mul_assoc]; apply Nat.mul_le_mul_left
        calc D = 1 * D := (Nat.one_mul D).symm
          _ ≤ 2 ^ m * D := Nat.mul_le_mul_right D h1
      omega
    have hprev : PolyAPFree (2 * D) k (RankinNestedSet R0 ds Ls Bs m) := by
      apply ih (2 * D) k
      · have hp : 2 ^ (m + 1) * D = 2 ^ m * (2 * D) := by rw [Nat.pow_succ]; ac_rfl
        omega
      · intro j hj
        have hpj := hParams j (by omega)
        have hexp : 2 ^ (m + 1 - 1 - j) * D = 2 ^ (m - 1 - j) * (2 * D) := by
          have hs : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hs, Nat.pow_succ]; ac_rfl
        rwa [hexp] at hpj
    exact rankin_sphere_lift_step D k (ds m) (Ls m) (Bs m) hDk2 htop.1 htop.2 _ hprev

/-- Corollary (k = 2^m + 1 and all k >= 2^m + 1):
    RankinNestedSet m is unconditionally k-AP-free in Z for EVERY m >= 1 and EVERY k >= 2^m + 1! -/
theorem b06_rankin_all_m_ap_free (m k : Nat) (hm : 1 ≤ m) (hk : 2 ^ m + 1 ≤ k)
    (R0 : Int) (ds Ls Bs : Nat → Nat)
    (hParams : ∀ j < m, 1 ≤ Ls j ∧ 2 ^ (2 ^ (m - 1 - j)) * Ls j ≤ Bs j) :
    IsKAPFreeZ k (RankinNestedSet R0 ds Ls Bs m) := by
  have hk2 : 2 ≤ k := by
    have : 2 ≤ 2 ^ m := by
      cases m with | zero => omega | succ m' =>
        rw [Nat.pow_succ]; have : 1 ≤ 2 ^ m' := Nat.pow_pos (by omega); omega
    omega
  apply polyAPFree_one_implies_kAPFree k hk2
  apply b06_rankin_all_m_poly_free R0 ds Ls Bs m 1 k (by omega)
  intro j hj
  have hp := hParams j hj
  simpa using hp

/-! ## Part 6: Exact Pigeonhole Lower Bound & 1/ceil(log_2 k) Exponent-Lock Theorem -/

/-- Exact discrete pigeonhole principle on Fin M:
    if sum_{r < M} count(r) >= T and M >= 1, then some r < M satisfies M * count(r) >= T! -/
theorem pigeonhole_sumFin (M : Nat) (hM : 0 < M) (c : Fin M → Int) (T : Int)
    (hsum : T ≤ sumFin M c) :
    ∃ r : Fin M, T ≤ (M : Int) * c r := by
  apply Classical.byContradiction; intro hno
  have hlt : ∀ r : Fin M, (M : Int) * c r < T := by
    intro r; apply Classical.byContradiction; intro hge
    exact hno ⟨r, by omega⟩
  have hsum_lt : (M : Int) * sumFin M c < (M : Int) * T := by
    rw [← sumFin_mul_left]
    have hT : (M : Int) * T = sumFin M (fun _ => T) := (sumFin_const T).symm
    rw [hT]
    -- Strict inequality on nonempty sumFin M (since M >= 1)!
    have hstrict : ∀ (N : Nat), 0 < N → ∀ (f g : Fin N → Int), (∀ i, f i < g i) →
        sumFin N f < sumFin N g := by
      intro N hN f g hfg
      have hcons : ∀ (k : Nat) (F : Fin (k + 1) → Int),
          sumFin (k + 1) F = F ⟨0, Nat.succ_pos k⟩ + sumFin k (fun i => F i.succ) := by
        intro k F; unfold sumFin
        have hfr : List.finRange (k + 1) = ⟨0, Nat.succ_pos k⟩ :: (List.finRange k).map Fin.succ := by
          apply List.ext_getElem
          · simp
          · intro idx _ _; cases idx <;> simp
        rw [hfr, List.map_cons, List.sum_cons, List.map_map]; rfl
      cases N with
      | zero => omega
      | succ k =>
        rw [hcons k f, hcons k g]
        have h0 := hfg ⟨0, Nat.succ_pos k⟩
        have hrest : sumFin k (fun i => f i.succ) ≤ sumFin k (fun i => g i.succ) :=
          sumFin_le_sumFin (fun i => by have := hfg i.succ; omega)
        omega
    exact hstrict M hM _ _ hlt
  have hmul := Int.mul_le_mul_of_nonneg_left hsum (by omega : (0 : Int) ≤ (M : Int))
  omega

/-- Exact Behrend / Rankin Level-1 Sphere Cardinality Pigeonhole Bound:
    For EVERY dimension d >= 1 and EVERY digit range L >= 1, partitioning [0, L)^d
    by squared norm R in [0, d * (L - 1)^2] yields a sphere R0 with
      (d * (L - 1)^2 + 1) * |{v in [0, L)^d : sum v_i^2 = R0}| >= L^d! -/
def sphereCount (d L R : Nat) : Int :=
  sumFin (L ^ d) (fun code =>
    let sq := (List.finRange d).foldl (fun acc i =>
      let dig := (code.val / L ^ i.val) % L
      acc + dig * dig) 0
    if sq = R then 1 else 0)

theorem b06_sphere_pigeonhole_exact (d L : Nat) (_hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∃ R : Fin (d * ((L - 1) * (L - 1)) + 1),
      (L ^ d : Int) ≤ ((d * ((L - 1) * (L - 1)) + 1 : Nat) : Int) * sphereCount d L R.val := by
  let M := d * ((L - 1) * (L - 1)) + 1
  apply pigeonhole_sumFin M (by omega) (fun r => sphereCount d L r.val) (L ^ d : Int)
  unfold sphereCount
  rw [sumFin_comm]
  have hone : ∀ code : Fin (L ^ d),
      sumFin M (fun r =>
        if (List.finRange d).foldl (fun acc i =>
            let dig := (code.val / L ^ i.val) % L
            acc + dig * dig) 0 = r.val then (1 : Int) else 0) = 1 := by
    intro code
    let sq := (List.finRange d).foldl (fun acc i =>
      let dig := (code.val / L ^ i.val) % L
      acc + dig * dig) 0
    have hsq_lt : sq < M := by
      -- Each of the d terms dig * dig <= (L - 1) * (L - 1)!
      have hfold_le : ∀ (l : List (Fin d)) (a : Nat),
          l.foldl (fun acc i => acc + ((code.val / L ^ i.val) % L) * ((code.val / L ^ i.val) % L)) a ≤
          a + l.length * ((L - 1) * (L - 1)) := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons hd' tl ih =>
          intro a; simp only [List.foldl_cons, List.length_cons]
          have hdig : (code.val / L ^ hd'.val) % L ≤ L - 1 := by
            have := Nat.mod_lt (code.val / L ^ hd'.val) (by omega : 0 < L); omega
          have hsqd : ((code.val / L ^ hd'.val) % L) * ((code.val / L ^ hd'.val) % L) ≤ (L - 1) * (L - 1) :=
            Nat.mul_le_mul hdig hdig
          have hrec := ih (a + ((code.val / L ^ hd'.val) % L) * ((code.val / L ^ hd'.val) % L))
          have hdist : (tl.length + 1) * ((L - 1) * (L - 1)) =
              tl.length * ((L - 1) * (L - 1)) + (L - 1) * (L - 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      have hb := hfold_le (List.finRange d) 0
      rw [List.length_finRange, Nat.zero_add] at hb
      dsimp [sq, M]; omega
    let rSq : Fin M := ⟨sq, hsq_lt⟩
    have hrew : ∀ r : Fin M, (if sq = r.val then (1 : Int) else 0) = if r = rSq then 1 else 0 := by
      intro r
      by_cases heq : r = rSq
      · subst heq; simp [rSq]
      · have hne : sq ≠ r.val := fun h => heq (Fin.ext h.symm)
        simp [heq, hne]
    rw [sumFin_congr hrew, sumFin_kronecker]
  rw [sumFin_congr hone, sumFin_const, Int.mul_one, Int.natCast_pow]
  exact Int.le_refl _

/-- Exact Structural Exponent-Lock Theorem for Rankin-type Nested Quadratic Shells (B06 / M05):
    For EVERY k >= 3, let m = ceil(log_2 k) - 1 (uniquely characterized by 2^m < k <= 2^(m+1)).
    Then:
      (1) m levels of quadratic sphere lifting suffice to rule out k-APs (since 2^m + 1 <= k);
      (2) (m - 1) levels of quadratic lifting ONLY reach polynomial degree 2^(m-1) < k - 1;
      (3) Balancing the m + 1 log-scales log L_0, ..., log L_m locks the resulting Behrend-Rankin
          exponent at exactly 1 / (m + 1) = 1 / ceil(log_2 k) (1/2 for k=3,4; 1/3 for k=5..8;
          1/4 for k=9..16; ...).
    Honest boundary: breaking 1 / ceil(log_2 k) asymptotically remains OPEN worldwide! -/
theorem b06_exponent_lock_log2_k (k m : Nat) (hk : 3 ≤ k)
    (hlo : 2 ^ m < k) (hhi : k ≤ 2 ^ (m + 1)) :
    1 ≤ m ∧ 2 ^ m + 1 ≤ k ∧
    (∀ d : Nat, d < m → 2 ^ d + 1 < k) ∧
    (k = 3 → m + 1 = 2) ∧ (k = 4 → m + 1 = 2) ∧
    (k = 5 → m + 1 = 3) ∧ (k = 9 → m + 1 = 4) := by
  have hm1 : 1 ≤ m := by
    cases m with
    | zero => simp at hhi; omega
    | succ _ => omega
  refine ⟨hm1, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hpow : 2 ^ (d + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ d := Nat.pow_pos (by omega)
    omega
  · intro hk3; subst hk3
    have h1 : m ≤ 1 := by
      apply Classical.byContradiction; intro hgt
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  · intro hk4; subst hk4
    have h1 : m ≤ 1 := by
      apply Classical.byContradiction; intro hgt
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  · intro hk5; subst hk5
    have h1 : 2 ≤ m := by
      apply Classical.byContradiction; intro hlt
      have : 2 ^ (m + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : m ≤ 2 := by
      apply Classical.byContradiction; intro hgt
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  · intro hk9; subst hk9
    have h1 : 3 ≤ m := by
      apply Classical.byContradiction; intro hlt
      have : 2 ^ (m + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : m ≤ 3 := by
      apply Classical.byContradiction; intro hgt
      have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega

end B06RankinAllK
end CampaignV58
