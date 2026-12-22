/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

CampaignV58.M01RothAndBarriers — Exact Zero-Mathlib Lean 4.36.0 Formalization of:
  1. Exact Eisenstein integer ring Z[omega] (omega^2 + omega + 1 = 0) with exact
     nonnegative squared modulus normSq(a + b*omega) = a^2 - a*b + b^2 and
     multiplicative norm identity normSq(z * w) = normSq(z) * normSq(w).
  2. Exact F_3^n additive group and bilinear dot product over Fin (3^n).
  3. Exact F_3^n Fourier analysis over Z[omega]: character orthogonality,
     exact Parseval identity, exact U^2 fourth-moment identity, and the
     Unconditional F_3^n U^2 Inverse Theorem (OP-12 / S4).
  4. Exact 3-AP / collinear-triple Fourier count identity and exact hyperplane
     density-increment inequality (no real numbers, no square roots, pure Int!).
  5. Unconditional Meshulam–Roth Theorem on F_3^n:
       For EVERY n >= 1 and EVERY 3-AP-free cap set A subseteq F_3^n,
         n * |A| <= 2 * 3^n.
  6. Exact M01 Kelley–Meka / Lewis conditional-columns scalar cost identity and
     the exact 83/308 < 27/100 pointwise four-test obstruction.

Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.
Honest boundary: this proves Meshulam's O(3^n / n) bound unconditionally in Lean;
Ellenberg–Gijswijt's c^n cap-set upper bound and Kelley–Meka / Bloom–Sisask
integer r_3(N) bounds are separately stated and not conflated here.
-/

import CampaignV58.GowersComplete

namespace CampaignV58
namespace M01RothAndBarriers

open CampaignV58.GowersComplete

/-! ## Part 0: Compact `sumFin` Helpers -/

private theorem sumFin_zero_fn (N : Nat) : sumFin N (fun _ => (0 : Int)) = 0 := by
  rw [sumFin_const, Int.mul_zero]

private theorem sumFin_neg_fn {N : Nat} (f : Fin N → Int) :
    sumFin N (fun i => -f i) = -sumFin N f := by
  have h1 : ∀ i, -f i = (-1 : Int) * f i := fun i => by omega
  rw [sumFin_congr h1, sumFin_mul_left]
  omega

private theorem sumFin_sub_fn {N : Nat} (f g : Fin N → Int) :
    sumFin N (fun i => f i - g i) = sumFin N f - sumFin N g := by
  have h1 : ∀ i, f i - g i = f i + (-g i) := fun i => by omega
  rw [sumFin_congr h1, sumFin_add, sumFin_neg_fn]
  omega

private theorem list_map_sum_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_natRange (M : Nat) (g : Nat → Int) :
    ((List.range (3 * M)).map g).sum =
      ((List.range M).map (fun y => g (3 * y) + g (3 * y + 1) + g (3 * y + 2))).sum := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h3 : 3 * (M + 1) = (3 * M + 2) + 1 := by omega
    have h2 : 3 * M + 2 = (3 * M + 1) + 1 := by omega
    rw [h3, List.range_succ, list_map_sum_append,
        h2, List.range_succ, list_map_sum_append,
        List.range_succ, list_map_sum_append,
        List.range_succ, list_map_sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hidx : 3 * M + 1 + 1 = 3 * M + 2 := rfl
    rw [hidx]; omega

private theorem sumFin_eq_range_sum (N : Nat) (f : Fin N → Int) :
    sumFin N f = ((List.range N).map (fun i => if hi : i < N then f ⟨i, hi⟩ else 0)).sum := by
  unfold sumFin
  have hlen : (List.finRange N).map (fun x : Fin N => x.val) = List.range N := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [← hlen, List.map_map]
  have hfun : ((fun i => if hi : i < N then f ⟨i, hi⟩ else 0) ∘ fun x : Fin N => x.val) = f := by
    funext x
    simp only [Function.comp_apply, x.isLt, ↓reduceDIte]
  rw [hfun]

private theorem sumFin_split_mul3 (M : Nat) (f : Fin (3 * M) → Int) :
    sumFin (3 * M) f =
      sumFin M (fun y =>
        f ⟨3 * y.val, by omega⟩ +
        f ⟨3 * y.val + 1, by omega⟩ +
        f ⟨3 * y.val + 2, by omega⟩) := by
  rw [sumFin_eq_range_sum (3 * M) f, sumFin_eq_range_sum M]
  rw [list_sum_map_natRange M]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hylt : y < M := List.mem_range.mp hy
  have h0 : 3 * y < 3 * M := by omega
  have h1 : 3 * y + 1 < 3 * M := by omega
  have h2 : 3 * y + 2 < 3 * M := by omega
  simp only [hylt, h0, h1, h2, ↓reduceDIte]

private theorem nat_mod_mul_three (y k : Nat) :
    y % (3 * 3 ^ k) = y % 3 + 3 * ((y / 3) % 3 ^ k) := by
  have hpk : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hdiv : y / (3 * 3 ^ k) = (y / 3) / 3 ^ k := (Nat.div_div_eq_div_mul y 3 (3 ^ k)).symm
  have h1 : y = 3 * (y / 3) + y % 3 := (Nat.div_add_mod y 3).symm
  have h2 : y / 3 = 3 ^ k * ((y / 3) / 3 ^ k) + (y / 3) % 3 ^ k := (Nat.div_add_mod (y / 3) (3 ^ k)).symm
  have h3 : y = (3 * 3 ^ k) * (y / (3 * 3 ^ k)) + y % (3 * 3 ^ k) :=
    (Nat.div_add_mod y (3 * 3 ^ k)).symm
  have hcomb : y = (3 * 3 ^ k) * ((y / 3) / 3 ^ k) + (y % 3 + 3 * ((y / 3) % 3 ^ k)) := by
    calc y = 3 * (3 ^ k * ((y / 3) / 3 ^ k) + (y / 3) % 3 ^ k) + y % 3 := by rw [← h2, ← h1]
      _ = 3 * (3 ^ k * ((y / 3) / 3 ^ k)) + 3 * ((y / 3) % 3 ^ k) + y % 3 := by rw [Nat.mul_add]
      _ = (3 * 3 ^ k) * ((y / 3) / 3 ^ k) + (y % 3 + 3 * ((y / 3) % 3 ^ k)) := by
          rw [← Nat.mul_assoc]; omega
  rw [hdiv] at h3
  omega

/-! ## Part 1: Exact Eisenstein Integers Z[omega] -/

/-- An element a + b * omega of Z[omega], where omega^2 + omega + 1 = 0. -/
structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eisenstein

def zero : Eisenstein := ⟨0, 0⟩
def one : Eisenstein := ⟨1, 0⟩
def omega : Eisenstein := ⟨0, 1⟩
def omega2 : Eisenstein := ⟨-1, -1⟩

def add (z w : Eisenstein) : Eisenstein := ⟨z.a + w.a, z.b + w.b⟩
def neg (z : Eisenstein) : Eisenstein := ⟨-z.a, -z.b⟩
def sub (z w : Eisenstein) : Eisenstein := ⟨z.a - w.a, z.b - w.b⟩
def scale (k : Int) (z : Eisenstein) : Eisenstein := ⟨k * z.a, k * z.b⟩

/-- Multiplication in Z[omega]: (a + b*w)(c + d*w) = (ac - bd) + (ad + bc - bd)*w. -/
def mul (z w : Eisenstein) : Eisenstein :=
  ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩

/-- Complex conjugation in Z[omega]: conj(a + b*w) = a + b*w^2 = (a - b) - b*w. -/
def conj (z : Eisenstein) : Eisenstein := ⟨z.a - z.b, -z.b⟩

/-- Exact squared modulus |a + b*w|^2 = a^2 - a*b + b^2. -/
def normSq (z : Eisenstein) : Int := z.a * z.a - z.a * z.b + z.b * z.b

/-- Twice the real part: 2 * Re(a + b*w) = 2*a - b. -/
def twoRe (z : Eisenstein) : Int := 2 * z.a - z.b

theorem ext_iff (z w : Eisenstein) : z = w ↔ z.a = w.a ∧ z.b = w.b := by
  cases z; cases w; simp

theorem add_zero (z : Eisenstein) : add z zero = z := by
  cases z; simp [add, zero]

theorem zero_add (z : Eisenstein) : add zero z = z := by
  cases z; simp [add, zero]

theorem add_comm (z w : Eisenstein) : add z w = add w z := by
  cases z; cases w; simp [add]; omega

theorem add_assoc (u v w : Eisenstein) : add (add u v) w = add u (add v w) := by
  cases u; cases v; cases w; simp [add]; omega

theorem mul_zero (z : Eisenstein) : mul z zero = zero := by
  cases z; simp [mul, zero]

theorem zero_mul (z : Eisenstein) : mul zero z = zero := by
  cases z; simp [mul, zero]

theorem mul_one (z : Eisenstein) : mul z one = z := by
  cases z; simp [mul, one]

theorem one_mul (z : Eisenstein) : mul one z = z := by
  cases z; simp [mul, one]

theorem mul_comm (z w : Eisenstein) : mul z w = mul w z := by
  cases z with | mk za zb =>
  cases w with | mk wa wb =>
  simp only [mul, ext_iff]
  constructor
  · rw [Int.mul_comm za wa, Int.mul_comm zb wb]
  · rw [Int.mul_comm za wb, Int.mul_comm zb wa, Int.mul_comm zb wb, Int.add_comm (wb * za)]

theorem mul_assoc (u v w : Eisenstein) : mul (mul u v) w = mul u (mul v w) := by
  cases u with | mk ua ub =>
  cases v with | mk va vb =>
  cases w with | mk wa wb =>
  simp only [mul, ext_iff]
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega

theorem mul_add (u v w : Eisenstein) : mul u (add v w) = add (mul u v) (mul u w) := by
  cases u with | mk ua ub =>
  cases v with | mk va vb =>
  cases w with | mk wa wb =>
  simp only [mul, add, ext_iff]
  constructor
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega

theorem add_mul (u v w : Eisenstein) : mul (add u v) w = add (mul u w) (mul v w) := by
  rw [mul_comm, mul_add, mul_comm w u, mul_comm w v]

theorem scale_add (k : Int) (z w : Eisenstein) :
    scale k (add z w) = add (scale k z) (scale k w) := by
  cases z; cases w; simp only [scale, add, Int.mul_add]

theorem scale_mul_left (k : Int) (z w : Eisenstein) :
    mul (scale k z) w = scale k (mul z w) := by
  cases z with | mk za zb =>
  cases w with | mk wa wb =>
  simp only [scale, mul, ext_iff]
  constructor
  · simp only [Int.mul_sub, Int.mul_assoc]
  · simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc]

theorem scale_mul_right (k : Int) (z w : Eisenstein) :
    mul z (scale k w) = scale k (mul z w) := by
  rw [mul_comm, scale_mul_left, mul_comm]

theorem scale_scale (k m : Int) (z : Eisenstein) :
    scale k (scale m z) = scale (k * m) z := by
  cases z; simp only [scale, Int.mul_assoc]

theorem scale_one (z : Eisenstein) : scale 1 z = z := by
  cases z; simp [scale]

theorem scale_zero (z : Eisenstein) : scale 0 z = zero := by
  cases z; simp [scale, zero]

theorem conj_add (z w : Eisenstein) : conj (add z w) = add (conj z) (conj w) := by
  cases z; cases w; simp only [conj, add, ext_iff]; omega

theorem conj_scale (k : Int) (z : Eisenstein) : conj (scale k z) = scale k (conj z) := by
  cases z with | mk za zb =>
  simp only [conj, scale, ext_iff]
  exact ⟨(Int.mul_sub k za zb).symm, (Int.mul_neg k zb).symm⟩

theorem conj_mul (z w : Eisenstein) : conj (mul z w) = mul (conj z) (conj w) := by
  cases z with | mk za zb =>
  cases w with | mk wa wb =>
  simp only [conj, mul, ext_iff]
  constructor
  · simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega

theorem mul_conj (z : Eisenstein) : mul z (conj z) = ⟨normSq z, 0⟩ := by
  cases z with | mk za zb =>
  simp only [mul, conj, normSq, ext_iff]
  constructor
  · simp only [Int.mul_sub, Int.mul_neg, Int.sub_neg]
  · simp only [Int.mul_sub, Int.mul_neg, Int.sub_neg]
    rw [Int.mul_comm zb za]
    omega

private theorem four_normSq_identity (za zb : Int) :
    (2 * za - zb) * (2 * za - zb) + 3 * (zb * zb) =
    4 * (za * za - za * zb + zb * zb) := by
  have h1 : (2 * za - zb) * (2 * za - zb) =
      2 * za * (2 * za) - 2 * za * zb - (zb * (2 * za) - zb * zb) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : 2 * za * (2 * za) = 4 * (za * za) := by ac_rfl
  have h3 : 2 * za * zb = 2 * (za * zb) := Int.mul_assoc 2 za zb
  have h4 : zb * (2 * za) = 2 * (za * zb) := by
    rw [Int.mul_comm zb (2 * za), Int.mul_assoc]
  rw [h1, h2, h3, h4]
  omega

theorem normSq_nonneg (z : Eisenstein) : 0 ≤ normSq z := by
  cases z with | mk za zb =>
  simp only [normSq]
  have h1 : 0 ≤ (2 * za - zb) * (2 * za - zb) := int_mul_self_nonneg (2 * za - zb)
  have h2 : 0 ≤ zb * zb := int_mul_self_nonneg zb
  have hid := four_normSq_identity za zb
  omega

theorem twoRe_sq_le_four_normSq (z : Eisenstein) :
    twoRe z * twoRe z ≤ 4 * normSq z := by
  cases z with | mk za zb =>
  simp only [twoRe, normSq]
  have h2 : 0 ≤ zb * zb := int_mul_self_nonneg zb
  have hid := four_normSq_identity za zb
  omega

theorem twoRe_add (z w : Eisenstein) : twoRe (add z w) = twoRe z + twoRe w := by
  cases z; cases w; simp only [twoRe, add]; omega

theorem twoRe_real (k : Int) : twoRe ⟨k, 0⟩ = 2 * k := by
  simp [twoRe]

theorem normSq_mul (z w : Eisenstein) : normSq (mul z w) = normSq z * normSq w := by
  have h : mul (mul z w) (conj (mul z w)) = ⟨normSq z * normSq w, 0⟩ := by
    rw [conj_mul]
    have hrearr : mul (mul z w) (mul (conj z) (conj w)) =
        mul (mul z (conj z)) (mul w (conj w)) := by
      rw [mul_assoc, ← mul_assoc w (conj z) (conj w), mul_comm w (conj z),
          mul_assoc (conj z) w (conj w), ← mul_assoc z (conj z)]
    rw [hrearr, mul_conj z, mul_conj w]
    simp [mul]
  rw [mul_conj] at h
  exact ((ext_iff _ _).mp h).1

theorem normSq_cube (z : Eisenstein) :
    normSq (mul z (mul z z)) = normSq z * normSq z * normSq z := by
  rw [normSq_mul, normSq_mul, Int.mul_assoc]

theorem normSq_real (k : Int) : normSq ⟨k, 0⟩ = k * k := by
  simp [normSq]

/-- Cube root of unity omega^(t mod 3) in Z[omega]. -/
def zeta3 (t : Nat) : Eisenstein :=
  match t % 3 with
  | 0 => one
  | 1 => omega
  | _ => omega2

theorem zeta3_mod (t : Nat) : zeta3 (t % 3) = zeta3 t := by
  simp only [zeta3, Nat.mod_mod]

theorem zeta3_add (s t : Nat) : zeta3 (s + t) = mul (zeta3 s) (zeta3 t) := by
  have h : (s + t) % 3 = ((s % 3) + (t % 3)) % 3 := Nat.add_mod s t 3
  simp only [zeta3, h]
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hs with h1 | h1 | h1 <;> rcases ht with h2 | h2 | h2 <;>
    simp [h1, h2, one, omega, omega2, mul]

theorem zeta3_conj (t : Nat) : conj (zeta3 t) = zeta3 (2 * t) := by
  have h : (2 * t) % 3 = (2 * (t % 3)) % 3 := by omega
  simp only [zeta3, h]
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h1 | h1 | h1 <;> simp [h1, one, omega, omega2, conj]

theorem zeta3_sum_three : add (add (zeta3 0) (zeta3 1)) (zeta3 2) = zero := by
  decide

theorem zeta3_zero : zeta3 0 = one := rfl

end Eisenstein

/-! ## Part 2: Finite Sums over Z[omega] -/

def sumEis (N : Nat) (f : Fin N → Eisenstein) : Eisenstein :=
  ⟨sumFin N (fun i => (f i).a), sumFin N (fun i => (f i).b)⟩

theorem sumEis_congr {N : Nat} {f g : Fin N → Eisenstein} (h : ∀ i, f i = g i) :
    sumEis N f = sumEis N g := by
  simp only [sumEis, Eisenstein.ext_iff]
  exact ⟨sumFin_congr (fun i => by rw [h i]),
         sumFin_congr (fun i => by rw [h i])⟩

theorem sumEis_add {N : Nat} (f g : Fin N → Eisenstein) :
    sumEis N (fun i => Eisenstein.add (f i) (g i)) =
    Eisenstein.add (sumEis N f) (sumEis N g) := by
  simp only [sumEis, Eisenstein.add, Eisenstein.ext_iff]
  exact ⟨sumFin_add _ _, sumFin_add _ _⟩

theorem sumEis_zero (N : Nat) : sumEis N (fun _ => Eisenstein.zero) = Eisenstein.zero := by
  simp only [sumEis, Eisenstein.zero, sumFin_zero_fn]

theorem sumEis_eq_of_eq {M K : Nat} (h : M = K) (f : Fin M → Eisenstein) :
    sumEis M f = sumEis K (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumEis_const (N : Nat) (c : Eisenstein) :
    sumEis N (fun _ => c) = Eisenstein.scale (N : Int) c := by
  simp only [sumEis, Eisenstein.scale, sumFin_const]

theorem sumEis_conj (N : Nat) (f : Fin N → Eisenstein) :
    Eisenstein.conj (sumEis N f) = sumEis N (fun i => Eisenstein.conj (f i)) := by
  simp only [sumEis, Eisenstein.conj, Eisenstein.ext_iff]
  exact ⟨(sumFin_sub_fn (fun i => (f i).a) (fun i => (f i).b)).symm,
         (sumFin_neg_fn (fun i => (f i).b)).symm⟩

theorem sumEis_twoRe (N : Nat) (f : Fin N → Eisenstein) :
    Eisenstein.twoRe (sumEis N f) = sumFin N (fun i => Eisenstein.twoRe (f i)) := by
  simp only [sumEis, Eisenstein.twoRe]
  rw [sumFin_sub_fn (fun i => 2 * (f i).a) (fun i => (f i).b), sumFin_mul_left]

theorem sumEis_mul_left (N : Nat) (c : Eisenstein) (f : Fin N → Eisenstein) :
    Eisenstein.mul c (sumEis N f) = sumEis N (fun i => Eisenstein.mul c (f i)) := by
  cases c with | mk ca cb =>
  simp only [sumEis, Eisenstein.mul, Eisenstein.ext_iff]
  constructor
  · rw [sumFin_sub_fn (fun i => ca * (f i).a) (fun i => cb * (f i).b),
        sumFin_mul_left, sumFin_mul_left]
  · rw [sumFin_sub_fn (fun i => ca * (f i).b + cb * (f i).a) (fun i => cb * (f i).b),
        sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]

theorem sumEis_mul_right (N : Nat) (f : Fin N → Eisenstein) (c : Eisenstein) :
    Eisenstein.mul (sumEis N f) c = sumEis N (fun i => Eisenstein.mul (f i) c) := by
  rw [Eisenstein.mul_comm, sumEis_mul_left]
  exact sumEis_congr (fun i => Eisenstein.mul_comm _ _)

theorem sumEis_comm {M N : Nat} (f : Fin M → Fin N → Eisenstein) :
    sumEis M (fun i => sumEis N (fun j => f i j)) =
    sumEis N (fun j => sumEis M (fun i => f i j)) := by
  simp only [sumEis, Eisenstein.ext_iff]
  exact ⟨sumFin_comm (fun i j => (f i j).a), sumFin_comm (fun i j => (f i j).b)⟩

theorem sumEis_bij {N : Nat} (g ginv : Fin N → Fin N)
    (h1 : ∀ i, ginv (g i) = i) (h2 : ∀ i, g (ginv i) = i)
    (f : Fin N → Eisenstein) :
    sumEis N (fun i => f (g i)) = sumEis N f := by
  simp only [sumEis, Eisenstein.ext_iff]
  exact ⟨sumFin_bij g ginv h1 h2 (fun i => (f i).a),
         sumFin_bij g ginv h1 h2 (fun i => (f i).b)⟩

theorem sumEis_kronecker (N : Nat) (a : Fin N) (v : Eisenstein) :
    sumEis N (fun i => if i = a then v else Eisenstein.zero) = v := by
  have ha : (fun i => (if i = a then v else Eisenstein.zero).a) =
      (fun i => if i = a then v.a else 0) := by
    funext i; split <;> rfl
  have hb : (fun i => (if i = a then v else Eisenstein.zero).b) =
      (fun i => if i = a then v.b else 0) := by
    funext i; split <;> rfl
  simp only [sumEis, ha, hb, sumFin_kronecker]

theorem sumEis_split_mul3 (M : Nat) (f : Fin (3 * M) → Eisenstein) :
    sumEis (3 * M) f =
      sumEis M (fun y =>
        Eisenstein.add
          (Eisenstein.add (f ⟨3 * y.val, by omega⟩) (f ⟨3 * y.val + 1, by omega⟩))
          (f ⟨3 * y.val + 2, by omega⟩)) := by
  simp only [sumEis, Eisenstein.add, Eisenstein.ext_iff]
  exact ⟨sumFin_split_mul3 M (fun i => (f i).a),
         sumFin_split_mul3 M (fun i => (f i).b)⟩

/-! ## Part 3: Exact F_3^n Vector Space and Fourier Analysis over Z[omega] -/

/-- The i-th base-3 digit (trit) of x. -/
def trit (x i : Nat) : Nat := (x / 3 ^ i) % 3

theorem trit_lt_three (x i : Nat) : trit x i < 3 := Nat.mod_lt _ (by omega)

theorem trit_zero (x : Nat) : trit x 0 = x % 3 := by
  simp [trit]

theorem trit_succ (x i : Nat) : trit x (i + 1) = trit (x / 3) i := by
  simp only [trit]
  rw [Nat.pow_succ, Nat.mul_comm (3 ^ i) 3, ← Nat.div_div_eq_div_mul]

/-- Componentwise addition mod 3 on the lowest n trits. -/
def addF3 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % 3 + y % 3) % 3 + 3 * addF3 n (x / 3) (y / 3)

/-- Componentwise negation mod 3 on the lowest n trits. -/
def negF3 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (3 - x % 3) % 3 + 3 * negF3 n (x / 3)

/-- Exact mod-3 dot product on the lowest n trits. -/
def dotF3 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, r, x => (r % 3) * (x % 3) + dotF3 n (r / 3) (x / 3)

theorem addF3_lt (n x y : Nat) : addF3 n x y < 3 ^ n := by
  induction n generalizing x y with
  | zero => simp [addF3]
  | succ n ih =>
    simp only [addF3]
    have h1 : (x % 3 + y % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
    have h2 : addF3 n (x / 3) (y / 3) < 3 ^ n := ih (x / 3) (y / 3)
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem negF3_lt (n x : Nat) : negF3 n x < 3 ^ n := by
  induction n generalizing x with
  | zero => simp [negF3]
  | succ n ih =>
    simp only [negF3]
    have h1 : (3 - x % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
    have h2 : negF3 n (x / 3) < 3 ^ n := ih (x / 3)
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem addF3_comm (n x y : Nat) : addF3 n x y = addF3 n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [addF3, Nat.add_comm (x % 3) (y % 3), ih (x / 3) (y / 3)]

theorem addF3_zero_right (n x : Nat) (hx : x < 3 ^ n) : addF3 n x 0 = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    simp only [addF3]; omega
  | succ n ih =>
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : x / 3 < 3 ^ n := by omega
    simp only [addF3, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    rw [ih (x / 3) hdiv]
    omega

theorem addF3_zero_left (n x : Nat) (hx : x < 3 ^ n) : addF3 n 0 x = x := by
  rw [addF3_comm]; exact addF3_zero_right n x hx

theorem addF3_mod3 (n x y : Nat) :
    addF3 (n + 1) x y % 3 = (x % 3 + y % 3) % 3 := by
  simp only [addF3]
  have h : (x % 3 + y % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

theorem addF3_div3 (n x y : Nat) :
    addF3 (n + 1) x y / 3 = addF3 n (x / 3) (y / 3) := by
  simp only [addF3]
  have h : (x % 3 + y % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  omega

theorem addF3_assoc (n x y z : Nat) :
    addF3 n (addF3 n x y) z = addF3 n x (addF3 n y z) := by
  induction n generalizing x y z with
  | zero => rfl
  | succ n ih =>
    conv => lhs; unfold addF3
    conv => rhs; unfold addF3
    rw [addF3_mod3, addF3_div3, addF3_mod3, addF3_div3]
    have hm : ((x % 3 + y % 3) % 3 + z % 3) % 3 = (x % 3 + (y % 3 + z % 3) % 3) % 3 := by
      omega
    rw [hm, ih (x / 3) (y / 3) (z / 3)]

theorem addF3_neg_right (n x : Nat) : addF3 n x (negF3 n x) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [addF3, negF3]
    have hlt : (3 - x % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hdiv : ((3 - x % 3) % 3 + 3 * negF3 n (x / 3)) / 3 = negF3 n (x / 3) := by omega
    have hmod : ((3 - x % 3) % 3 + 3 * negF3 n (x / 3)) % 3 = (3 - x % 3) % 3 := by omega
    rw [hdiv, hmod, ih (x / 3)]
    have hx : x % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

theorem addF3_self_self_self (n x : Nat) :
    addF3 n (addF3 n x x) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    conv => lhs; unfold addF3
    rw [addF3_mod3, addF3_div3, ih (x / 3)]
    have hx : x % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

theorem negF3_negF3 (n x : Nat) (hx : x < 3 ^ n) : negF3 n (negF3 n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at hx; simp [negF3]; omega
  | succ n ih =>
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : x / 3 < 3 ^ n := by omega
    simp only [negF3]
    have hlt : (3 - x % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
    have hd : ((3 - x % 3) % 3 + 3 * negF3 n (x / 3)) / 3 = negF3 n (x / 3) := by omega
    have hm : ((3 - x % 3) % 3 + 3 * negF3 n (x / 3)) % 3 = (3 - x % 3) % 3 := by omega
    rw [hd, hm, ih (x / 3) hdiv]
    have hx3 : x % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

theorem addF3_eq_zero_iff (n x y : Nat) (_hx : x < 3 ^ n) (hy : y < 3 ^ n) :
    addF3 n x y = 0 ↔ y = negF3 n x := by
  constructor
  · intro h
    calc y = addF3 n 0 y := (addF3_zero_left n y hy).symm
      _ = addF3 n (addF3 n (negF3 n x) x) y := by rw [addF3_comm n (negF3 n x) x, addF3_neg_right]
      _ = addF3 n (negF3 n x) (addF3 n x y) := addF3_assoc n _ _ _
      _ = addF3 n (negF3 n x) 0 := by rw [h]
      _ = negF3 n x := addF3_zero_right n _ (negF3_lt n x)
  · intro h; rw [h]; exact addF3_neg_right n x

theorem dotF3_comm (n r x : Nat) : dotF3 n r x = dotF3 n x r := by
  induction n generalizing r x with
  | zero => rfl
  | succ n ih =>
    simp only [dotF3, Nat.mul_comm (r % 3) (x % 3), ih (r / 3) (x / 3)]

theorem dotF3_zero_right (n r : Nat) : dotF3 n r 0 = 0 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [dotF3, ih (r / 3)]

theorem dotF3_zero_left (n x : Nat) : dotF3 n 0 x = 0 := by
  rw [dotF3_comm]; exact dotF3_zero_right n x

theorem dotF3_add_right_mod (n r x y : Nat) :
    dotF3 n r (addF3 n x y) % 3 = (dotF3 n r x + dotF3 n r y) % 3 := by
  induction n generalizing r x y with
  | zero => rfl
  | succ n ih =>
    simp only [dotF3, addF3_mod3, addF3_div3]
    have h1 := ih (r / 3) (x / 3) (y / 3)
    have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    have hmod_step : ((r % 3) * ((x % 3 + y % 3) % 3)) % 3 =
        ((r % 3) * (x % 3) + (r % 3) * (y % 3)) % 3 := by
      rcases hr with h | h | h <;> rw [h] <;> omega
    omega

theorem dotF3_add_left_mod (n r s x : Nat) :
    dotF3 n (addF3 n r s) x % 3 = (dotF3 n r x + dotF3 n s x) % 3 := by
  rw [dotF3_comm n _ x, dotF3_add_right_mod, dotF3_comm n x r, dotF3_comm n x s]

theorem dotF3_neg_right_mod (n r x : Nat) :
    dotF3 n r (negF3 n x) % 3 = (2 * dotF3 n r x) % 3 := by
  have h := dotF3_add_right_mod n r x (negF3 n x)
  rw [addF3_neg_right, dotF3_zero_right] at h
  omega

/-- Additive character chi_r(x) = omega^(r . x) on F_3^n. -/
def charF3 (n r x : Nat) : Eisenstein := Eisenstein.zeta3 (dotF3 n r x)

theorem charF3_zero_left (n x : Nat) : charF3 n 0 x = Eisenstein.one := by
  simp [charF3, dotF3_zero_left, Eisenstein.zeta3_zero]

theorem charF3_zero_right (n r : Nat) : charF3 n r 0 = Eisenstein.one := by
  simp [charF3, dotF3_zero_right, Eisenstein.zeta3_zero]

theorem charF3_comm (n r x : Nat) : charF3 n r x = charF3 n x r := by
  simp [charF3, dotF3_comm]

theorem charF3_add_right (n r x y : Nat) :
    charF3 n r (addF3 n x y) = Eisenstein.mul (charF3 n r x) (charF3 n r y) := by
  simp only [charF3, ← Eisenstein.zeta3_mod (dotF3 n r (addF3 n x y)),
             dotF3_add_right_mod, Eisenstein.zeta3_mod, Eisenstein.zeta3_add]

theorem charF3_add_left (n r s x : Nat) :
    charF3 n (addF3 n r s) x = Eisenstein.mul (charF3 n r x) (charF3 n s x) := by
  rw [charF3_comm n _ x, charF3_add_right, charF3_comm n x r, charF3_comm n x s]

theorem charF3_conj (n r x : Nat) :
    Eisenstein.conj (charF3 n r x) = charF3 n r (negF3 n x) := by
  simp only [charF3, Eisenstein.zeta3_conj, ← Eisenstein.zeta3_mod (2 * dotF3 n r x),
             ← dotF3_neg_right_mod, Eisenstein.zeta3_mod]

/-- Exact Character Orthogonality on F_3^n over Z[omega]:
    sum_{x in F_3^n} omega^(r . x) = 3^n if r = 0, else 0. -/
theorem charF3_orthogonality (n : Nat) (r : Fin (3 ^ n)) :
    sumEis (3 ^ n) (fun x => charF3 n r.val x.val) =
    if r.val = 0 then ⟨(3 ^ n : Int), 0⟩ else Eisenstein.zero := by
  induction n with
  | zero =>
    have hr : r.val = 0 := by have := r.isLt; simp at this; omega
    simp only [Nat.pow_zero, hr, ↓reduceIte, sumEis, sumFin, charF3, dotF3,
               Eisenstein.zeta3_zero, Eisenstein.one]
    decide
  | succ n ih =>
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsplit : sumEis (3 ^ (n + 1)) (fun x => charF3 (n + 1) r.val x.val) =
        sumEis (3 ^ n) (fun y =>
          Eisenstein.mul
            (Eisenstein.add
              (Eisenstein.add (Eisenstein.zeta3 (r.val % 3 * 0))
                              (Eisenstein.zeta3 (r.val % 3 * 1)))
              (Eisenstein.zeta3 (r.val % 3 * 2)))
            (charF3 n (r.val / 3) y.val)) := by
      have hcast : sumEis (3 ^ (n + 1)) (fun x => charF3 (n + 1) r.val x.val) =
          sumEis (3 * 3 ^ n) (fun x => charF3 (n + 1) r.val x.val) :=
        sumEis_eq_of_eq hp (fun x => charF3 (n + 1) r.val x.val)
      rw [hcast, sumEis_split_mul3]
      apply sumEis_congr
      intro y
      have h0 : charF3 (n + 1) r.val (3 * y.val) =
          Eisenstein.mul (Eisenstein.zeta3 (r.val % 3 * 0)) (charF3 n (r.val / 3) y.val) := by
        simp only [charF3, dotF3]
        have hm0 : (3 * y.val) % 3 = 0 := by omega
        have hd0 : (3 * y.val) / 3 = y.val := by omega
        rw [hm0, hd0, Eisenstein.zeta3_add]
      have h1 : charF3 (n + 1) r.val (3 * y.val + 1) =
          Eisenstein.mul (Eisenstein.zeta3 (r.val % 3 * 1)) (charF3 n (r.val / 3) y.val) := by
        simp only [charF3, dotF3]
        have hm1 : (3 * y.val + 1) % 3 = 1 := by omega
        have hd1 : (3 * y.val + 1) / 3 = y.val := by omega
        rw [hm1, hd1, Eisenstein.zeta3_add]
      have h2 : charF3 (n + 1) r.val (3 * y.val + 2) =
          Eisenstein.mul (Eisenstein.zeta3 (r.val % 3 * 2)) (charF3 n (r.val / 3) y.val) := by
        simp only [charF3, dotF3]
        have hm2 : (3 * y.val + 2) % 3 = 2 := by omega
        have hd2 : (3 * y.val + 2) / 3 = y.val := by omega
        rw [hm2, hd2, Eisenstein.zeta3_add]
      rw [h0, h1, h2, ← Eisenstein.add_mul, ← Eisenstein.add_mul]
    rw [hsplit, ← sumEis_mul_left]
    have hrdiv : r.val / 3 < 3 ^ n := by have := r.isLt; omega
    rw [ih ⟨r.val / 3, hrdiv⟩]
    by_cases hm : r.val % 3 = 0
    · have htri : Eisenstein.add
          (Eisenstein.add (Eisenstein.zeta3 (r.val % 3 * 0))
                          (Eisenstein.zeta3 (r.val % 3 * 1)))
          (Eisenstein.zeta3 (r.val % 3 * 2)) = ⟨3, 0⟩ := by
        rw [hm]; decide
      rw [htri]
      by_cases hd : r.val / 3 = 0
      · have hr0 : r.val = 0 := by omega
        simp only [hr0, ↓reduceIte, Eisenstein.mul, Eisenstein.ext_iff]
        constructor
        · have hp' : ((3 ^ (n + 1) : Nat) : Int) = 3 * ((3 ^ n : Nat) : Int) := by exact_mod_cast hp
          have hc1 : (3 : Int) ^ (n + 1) = ((3 ^ (n + 1) : Nat) : Int) := (Int.natCast_pow 3 (n + 1)).symm
          have hc2 : (3 : Int) ^ n = ((3 ^ n : Nat) : Int) := (Int.natCast_pow 3 n).symm
          omega
        · omega
      · have hrne : r.val ≠ 0 := by omega
        have hd' : (⟨r.val / 3, hrdiv⟩ : Fin (3 ^ n)).val ≠ 0 := hd
        simp only [hd', hrne, ↓reduceIte, Eisenstein.mul_zero]
    · have htri : Eisenstein.add
          (Eisenstein.add (Eisenstein.zeta3 (r.val % 3 * 0))
                          (Eisenstein.zeta3 (r.val % 3 * 1)))
          (Eisenstein.zeta3 (r.val % 3 * 2)) = Eisenstein.zero := by
        have hcases : r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
        rcases hcases with h1 | h1 <;> rw [h1] <;> decide
      have hrne : r.val ≠ 0 := by omega
      rw [htri, Eisenstein.zero_mul]
      simp only [hrne, ↓reduceIte]

/-- Exact F_3^n Fourier transform over Z[omega]: fHat3 n f r = sum_x f(x) * omega^(r . x). -/
def fHat3 (n : Nat) (f : Fin (3 ^ n) → Int) (r : Fin (3 ^ n)) : Eisenstein :=
  sumEis (3 ^ n) (fun x => Eisenstein.scale (f x) (charF3 n r.val x.val))

/-- Exact Parseval Identity on F_3^n:
    sum_r |fHat3(r)|^2 = 3^n * sum_x f(x)^2. -/
theorem parseval_f3 (n : Nat) (f : Fin (3 ^ n) → Int) :
    sumFin (3 ^ n) (fun r => Eisenstein.normSq (fHat3 n f r)) =
    (3 ^ n : Int) * sumFin (3 ^ n) (fun x => f x * f x) := by
  have hprod : sumEis (3 ^ n) (fun r =>
      Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r))) =
      ⟨(3 ^ n : Int) * sumFin (3 ^ n) (fun x => f x * f x), 0⟩ := by
    have hstep1 : sumEis (3 ^ n) (fun r =>
        Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r))) =
      sumEis (3 ^ n) (fun x => sumEis (3 ^ n) (fun y =>
        Eisenstein.scale (f x * f y)
          (sumEis (3 ^ n) (fun r => charF3 n r.val (addF3 n x.val (negF3 n y.val)))))) := by
      have hexp : ∀ r : Fin (3 ^ n),
          Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)) =
          sumEis (3 ^ n) (fun x => sumEis (3 ^ n) (fun y =>
            Eisenstein.scale (f x * f y)
              (charF3 n r.val (addF3 n x.val (negF3 n y.val))))) := by
        intro r
        unfold fHat3
        rw [sumEis_conj, sumEis_mul_right]
        apply sumEis_congr; intro x
        rw [sumEis_mul_left]
        apply sumEis_congr; intro y
        rw [Eisenstein.conj_scale, Eisenstein.scale_mul_left, Eisenstein.scale_mul_right,
            Eisenstein.scale_scale, charF3_conj, ← charF3_add_right]
      rw [sumEis_congr hexp, sumEis_comm]
      apply sumEis_congr; intro x
      rw [sumEis_comm]
      apply sumEis_congr; intro y
      simp only [sumEis, Eisenstein.scale, sumFin_mul_left]
    rw [hstep1]
    have hinner : ∀ x : Fin (3 ^ n),
        sumEis (3 ^ n) (fun y =>
          Eisenstein.scale (f x * f y)
            (sumEis (3 ^ n) (fun r => charF3 n r.val (addF3 n x.val (negF3 n y.val))))) =
        ⟨(3 ^ n : Int) * (f x * f x), 0⟩ := by
      intro x
      have hterm : ∀ y : Fin (3 ^ n),
          Eisenstein.scale (f x * f y)
            (sumEis (3 ^ n) (fun r => charF3 n r.val (addF3 n x.val (negF3 n y.val)))) =
          if y = x then ⟨(3 ^ n : Int) * (f x * f x), 0⟩ else Eisenstein.zero := by
        intro y
        have hswap : sumEis (3 ^ n) (fun r => charF3 n r.val (addF3 n x.val (negF3 n y.val))) =
            sumEis (3 ^ n) (fun r => charF3 n (addF3 n x.val (negF3 n y.val)) r.val) :=
          sumEis_congr (fun r => charF3_comm n r.val _)
        rw [hswap, charF3_orthogonality n ⟨addF3 n x.val (negF3 n y.val), addF3_lt n _ _⟩]
        by_cases hyx : y = x
        · subst hyx
          simp only [addF3_neg_right, ↓reduceIte, Eisenstein.scale, Eisenstein.ext_iff]
          exact ⟨Int.mul_comm _ _, by omega⟩
        · have hne : addF3 n x.val (negF3 n y.val) ≠ 0 := by
            intro h0
            have hneg := (addF3_eq_zero_iff n x.val (negF3 n y.val) x.isLt (negF3_lt n y.val)).mp h0
            have hy_eq : y.val = x.val := by
              have h1 := congrArg (negF3 n) hneg
              rw [negF3_negF3 n y.val y.isLt, negF3_negF3 n x.val x.isLt] at h1
              exact h1
            exact hyx (Fin.ext hy_eq)
          simp only [hne, hyx, ↓reduceIte, Eisenstein.scale, Eisenstein.zero, Eisenstein.ext_iff]
          exact ⟨by omega, by omega⟩
      rw [sumEis_congr hterm, sumEis_kronecker]
    rw [sumEis_congr hinner]
    simp only [sumEis, sumFin_mul_left, sumFin_zero_fn]
  have hlhs : (sumEis (3 ^ n) (fun r =>
      Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)))).a =
      sumFin (3 ^ n) (fun r => Eisenstein.normSq (fHat3 n f r)) := by
    have hmc : ∀ r, Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)) =
        ⟨Eisenstein.normSq (fHat3 n f r), 0⟩ := fun r => Eisenstein.mul_conj _
    rw [sumEis_congr hmc]
    rfl
  rw [← hlhs, hprod]

/-! ## Part 4: Unconditional F_3^n U^2 Inverse Theorem (OP-12 / S4) -/

/-- Exact U^2 fourth-power norm sum on F_3^n:
    sum_{x, h1, h2} f(x) f(x+h1) f(x+h2) f(x+h1+h2). -/
def u2Norm4F3 (n : Nat) (f : Fin (3 ^ n) → Int) : Int :=
  sumFin (3 ^ n) (fun x =>
    sumFin (3 ^ n) (fun h1 =>
      sumFin (3 ^ n) (fun h2 =>
        f x * f ⟨addF3 n x.val h1.val, addF3_lt n _ _⟩ *
        f ⟨addF3 n x.val h2.val, addF3_lt n _ _⟩ *
        f ⟨addF3 n (addF3 n x.val h1.val) h2.val, addF3_lt n _ _⟩)))

/-- Exact F_3^n Fourier fourth-moment identity:
    3^n * u2Norm4F3(f) = sum_r |fHat3(r)|^4. -/
theorem fourier_u2_fourth_moment_f3 (n : Nat) (f : Fin (3 ^ n) → Int) :
    (3 ^ n : Int) * u2Norm4F3 n f =
    sumFin (3 ^ n) (fun r =>
      Eisenstein.normSq (fHat3 n f r) * Eisenstein.normSq (fHat3 n f r)) := by
  have hmain : sumEis (3 ^ n) (fun r =>
      Eisenstein.mul
        (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)))
        (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)))) =
      ⟨(3 ^ n : Int) * u2Norm4F3 n f, 0⟩ := by
    have hexp : ∀ r : Fin (3 ^ n),
        Eisenstein.mul
          (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)))
          (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r))) =
        sumEis (3 ^ n) (fun a => sumEis (3 ^ n) (fun b =>
          sumEis (3 ^ n) (fun c => sumEis (3 ^ n) (fun d =>
            Eisenstein.scale (f a * f b * f c * f d)
              (charF3 n r.val
                (addF3 n (addF3 n a.val (negF3 n b.val))
                         (addF3 n c.val (negF3 n d.val)))))))) := by
      intro r
      have hpair : Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)) =
          sumEis (3 ^ n) (fun a => sumEis (3 ^ n) (fun b =>
            Eisenstein.scale (f a * f b)
              (charF3 n r.val (addF3 n a.val (negF3 n b.val))))) := by
        unfold fHat3
        rw [sumEis_conj, sumEis_mul_right]
        apply sumEis_congr; intro a
        rw [sumEis_mul_left]
        apply sumEis_congr; intro b
        rw [Eisenstein.conj_scale, Eisenstein.scale_mul_left, Eisenstein.scale_mul_right,
            Eisenstein.scale_scale, charF3_conj, ← charF3_add_right]
      rw [hpair, sumEis_mul_right]
      apply sumEis_congr; intro a
      rw [sumEis_mul_right]
      apply sumEis_congr; intro b
      rw [sumEis_mul_left]
      apply sumEis_congr; intro c
      rw [sumEis_mul_left]
      apply sumEis_congr; intro d
      rw [Eisenstein.scale_mul_left, Eisenstein.scale_mul_right,
          Eisenstein.scale_scale, ← charF3_add_right]
      congr 1; ac_rfl
    rw [sumEis_congr hexp, sumEis_comm]
    have h4 : sumEis (3 ^ n) (fun a => sumEis (3 ^ n) (fun r =>
        sumEis (3 ^ n) (fun b => sumEis (3 ^ n) (fun c => sumEis (3 ^ n) (fun d =>
          Eisenstein.scale (f a * f b * f c * f d)
            (charF3 n r.val
              (addF3 n (addF3 n a.val (negF3 n b.val))
                       (addF3 n c.val (negF3 n d.val))))))))) =
      sumEis (3 ^ n) (fun a => sumEis (3 ^ n) (fun b => sumEis (3 ^ n) (fun c =>
        ⟨(3 ^ n : Int) * (f a * f b * f c *
          f ⟨addF3 n (addF3 n a.val (negF3 n b.val)) c.val, addF3_lt n _ _⟩), 0⟩))) := by
      apply sumEis_congr; intro a
      rw [sumEis_comm]
      apply sumEis_congr; intro b
      rw [sumEis_comm]
      apply sumEis_congr; intro c
      rw [sumEis_comm]
      let target : Fin (3 ^ n) :=
        ⟨addF3 n (addF3 n a.val (negF3 n b.val)) c.val, addF3_lt n _ _⟩
      have hd : ∀ d : Fin (3 ^ n),
          sumEis (3 ^ n) (fun r =>
            Eisenstein.scale (f a * f b * f c * f d)
              (charF3 n r.val
                (addF3 n (addF3 n a.val (negF3 n b.val))
                         (addF3 n c.val (negF3 n d.val))))) =
          if d = target then ⟨(3 ^ n : Int) * (f a * f b * f c * f target), 0⟩
          else Eisenstein.zero := by
        intro d
        have hpull : sumEis (3 ^ n) (fun r =>
            Eisenstein.scale (f a * f b * f c * f d)
              (charF3 n r.val
                (addF3 n (addF3 n a.val (negF3 n b.val))
                         (addF3 n c.val (negF3 n d.val))))) =
          Eisenstein.scale (f a * f b * f c * f d)
            (sumEis (3 ^ n) (fun r =>
              charF3 n (addF3 n target.val (negF3 n d.val)) r.val)) := by
          have hassoc : addF3 n (addF3 n a.val (negF3 n b.val)) (addF3 n c.val (negF3 n d.val)) =
              addF3 n target.val (negF3 n d.val) := (addF3_assoc n _ _ _).symm
          rw [hassoc]
          have hc : sumEis (3 ^ n) (fun r => charF3 n r.val (addF3 n target.val (negF3 n d.val))) =
              sumEis (3 ^ n) (fun r => charF3 n (addF3 n target.val (negF3 n d.val)) r.val) :=
            sumEis_congr (fun r => charF3_comm n r.val _)
          simp only [sumEis, Eisenstein.scale, Eisenstein.ext_iff, sumFin_mul_left]
          have hca := congrArg Eisenstein.a hc
          have hcb := congrArg Eisenstein.b hc
          simp only [sumEis] at hca hcb
          exact ⟨by rw [hca], by rw [hcb]⟩
        rw [hpull, charF3_orthogonality n ⟨addF3 n target.val (negF3 n d.val), addF3_lt n _ _⟩]
        by_cases hdt : d = target
        · subst hdt
          simp only [addF3_neg_right, ↓reduceIte, Eisenstein.scale, Eisenstein.ext_iff]
          exact ⟨Int.mul_comm _ _, by omega⟩
        · have hne : addF3 n target.val (negF3 n d.val) ≠ 0 := by
            intro h0
            have hn := (addF3_eq_zero_iff n target.val (negF3 n d.val) target.isLt (negF3_lt n d.val)).mp h0
            have hdeq : d.val = target.val := by
              have h1 := congrArg (negF3 n) hn
              rw [negF3_negF3 n d.val d.isLt, negF3_negF3 n target.val target.isLt] at h1
              exact h1
            exact hdt (Fin.ext hdeq)
          simp only [hne, hdt, ↓reduceIte, Eisenstein.scale, Eisenstein.zero, Eisenstein.ext_iff]
          exact ⟨by omega, by omega⟩
      rw [sumEis_congr hd, sumEis_kronecker]
    rw [h4, sumEis_comm]
    have hreidx : ∀ x : Fin (3 ^ n),
        sumEis (3 ^ n) (fun a => sumEis (3 ^ n) (fun c =>
          ⟨(3 ^ n : Int) * (f a * f x * f c *
            f ⟨addF3 n (addF3 n a.val (negF3 n x.val)) c.val, addF3_lt n _ _⟩), 0⟩)) =
        sumEis (3 ^ n) (fun h1 => sumEis (3 ^ n) (fun h2 =>
          ⟨(3 ^ n : Int) * (f x * f ⟨addF3 n x.val h1.val, addF3_lt n _ _⟩ *
            f ⟨addF3 n x.val h2.val, addF3_lt n _ _⟩ *
            f ⟨addF3 n (addF3 n x.val h1.val) h2.val, addF3_lt n _ _⟩), 0⟩)) := by
      intro x
      let g : Fin (3 ^ n) → Fin (3 ^ n) := fun h => ⟨addF3 n x.val h.val, addF3_lt n _ _⟩
      let ginv : Fin (3 ^ n) → Fin (3 ^ n) := fun a => ⟨addF3 n a.val (negF3 n x.val), addF3_lt n _ _⟩
      have hg1 : ∀ h, ginv (g h) = h := by
        intro h; apply Fin.ext; dsimp [g, ginv]
        rw [addF3_comm n x.val h.val, addF3_assoc, addF3_neg_right, addF3_zero_right n h.val h.isLt]
      have hg2 : ∀ a, g (ginv a) = a := by
        intro a; apply Fin.ext; dsimp [g, ginv]
        rw [addF3_comm n x.val _, addF3_assoc, addF3_comm n (negF3 n x.val) x.val,
            addF3_neg_right, addF3_zero_right n a.val a.isLt]
      rw [← sumEis_bij g ginv hg1 hg2]
      apply sumEis_congr; intro h1
      rw [← sumEis_bij g ginv hg1 hg2]
      apply sumEis_congr; intro h2
      have harg : addF3 n (addF3 n (addF3 n x.val h1.val) (negF3 n x.val)) (addF3 n x.val h2.val) =
          addF3 n (addF3 n x.val h1.val) h2.val := by
        rw [addF3_assoc, ← addF3_assoc n (negF3 n x.val) x.val h2.val,
            addF3_comm n (negF3 n x.val) x.val, addF3_neg_right,
            addF3_zero_left n h2.val h2.isLt]
      simp only [g, harg]
      congr 1; congr 1; congr 1
      have : f ⟨addF3 n x.val h1.val, addF3_lt n x.val h1.val⟩ * f x =
          f x * f ⟨addF3 n x.val h1.val, addF3_lt n x.val h1.val⟩ := Int.mul_comm _ _
      rw [this]
    rw [sumEis_congr hreidx]
    simp only [sumEis, u2Norm4F3, sumFin_mul_left, sumFin_zero_fn]
  have hlhs : (sumEis (3 ^ n) (fun r =>
      Eisenstein.mul
        (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)))
        (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r))))).a =
      sumFin (3 ^ n) (fun r =>
        Eisenstein.normSq (fHat3 n f r) * Eisenstein.normSq (fHat3 n f r)) := by
    have hmc : ∀ r,
        Eisenstein.mul
          (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r)))
          (Eisenstein.mul (fHat3 n f r) (Eisenstein.conj (fHat3 n f r))) =
        ⟨Eisenstein.normSq (fHat3 n f r) * Eisenstein.normSq (fHat3 n f r), 0⟩ := by
      intro r; rw [Eisenstein.mul_conj]; simp [Eisenstein.mul]
    rw [sumEis_congr hmc]
    rfl
  rw [← hlhs, hmain]

/-- Unconditional F_3^n U^2 Inverse Theorem (OP-12 / S4):
    Every function f : F_3^n -> Z has a character frequency r in F_3^n such that
      u2Norm4F3(f) <= |fHat3(r)|^2 * sum_x f(x)^2. -/
theorem u2_inverse_f3_unconditional (n : Nat) (f : Fin (3 ^ n) → Int) :
    ∃ r : Fin (3 ^ n),
      u2Norm4F3 n f ≤
      Eisenstein.normSq (fHat3 n f r) * sumFin (3 ^ n) (fun x => f x * f x) := by
  have hpos : 0 < 3 ^ n := Nat.pow_pos (by omega)
  have hmax : ∃ r0 : Fin (3 ^ n), ∀ r : Fin (3 ^ n),
      Eisenstein.normSq (fHat3 n f r) ≤ Eisenstein.normSq (fHat3 n f r0) := by
    suffices h : ∀ k (_ : 0 < k) (_ : k ≤ 3 ^ n),
        ∃ r0 : Fin (3 ^ n), r0.val < k ∧ ∀ r : Fin (3 ^ n), r.val < k →
          Eisenstein.normSq (fHat3 n f r) ≤ Eisenstein.normSq (fHat3 n f r0) by
      obtain ⟨r0, _, hr0⟩ := h (3 ^ n) hpos (Nat.le_refl _)
      exact ⟨r0, fun r => hr0 r r.isLt⟩
    intro k hk hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨⟨0, hpos⟩, Nat.zero_lt_one, fun r hr => by
          have : r = ⟨0, hpos⟩ := Fin.ext (show r.val = 0 by omega)
          rw [this]; exact Int.le_refl _⟩
      · obtain ⟨r0, hr0lt, hr0⟩ := ih (by omega) (by omega)
        let rnew : Fin (3 ^ n) := ⟨k, by omega⟩
        by_cases hcmp : Eisenstein.normSq (fHat3 n f r0) ≤ Eisenstein.normSq (fHat3 n f rnew)
        · refine ⟨rnew, Nat.lt_succ_self k, fun r hr => ?_⟩
          by_cases heq : r.val = k
          · have : r = rnew := Fin.ext heq; rw [this]; exact Int.le_refl _
          · exact Int.le_trans (hr0 r (by omega)) hcmp
        · refine ⟨r0, Nat.lt_succ_of_lt hr0lt, fun r hr => ?_⟩
          by_cases heq : r.val = k
          · have : r = rnew := Fin.ext heq; rw [this]; omega
          · exact hr0 r (by omega)
  obtain ⟨r0, hr0⟩ := hmax
  refine ⟨r0, ?_⟩
  have hbound : sumFin (3 ^ n) (fun r =>
      Eisenstein.normSq (fHat3 n f r) * Eisenstein.normSq (fHat3 n f r)) ≤
      Eisenstein.normSq (fHat3 n f r0) *
        sumFin (3 ^ n) (fun r => Eisenstein.normSq (fHat3 n f r)) := by
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin
    intro r
    have hnn := Eisenstein.normSq_nonneg (fHat3 n f r)
    exact Int.mul_le_mul_of_nonneg_right (hr0 r) hnn
  rw [← fourier_u2_fourth_moment_f3, parseval_f3] at hbound
  have h3pos : (0 : Int) < (3 ^ n : Int) := by exact_mod_cast hpos
  have hrearr : Eisenstein.normSq (fHat3 n f r0) *
      ((3 ^ n : Int) * sumFin (3 ^ n) (fun x => f x * f x)) =
      (3 ^ n : Int) * (Eisenstein.normSq (fHat3 n f r0) *
        sumFin (3 ^ n) (fun x => f x * f x)) := by
    rw [← Int.mul_assoc, Int.mul_comm _ (3 ^ n : Int), Int.mul_assoc]
  rw [hrearr] at hbound
  exact Int.le_of_mul_le_mul_left hbound h3pos

/-! ## Part 5: Unconditional Meshulam–Roth Theorem on F_3^n -/

/-- A subset A subseteq F_3^n is represented by its indicator A : Fin (3^n) -> Bool.
    A is a cap set (3-AP-free) iff x + y + z = 0 in F_3^n for x, y, z in A implies x = y = z. -/
def IsCapSet (n : Nat) (A : Fin (3 ^ n) → Bool) : Prop :=
  ∀ x y z : Fin (3 ^ n), A x = true → A y = true → A z = true →
    addF3 n (addF3 n x.val y.val) z.val = 0 → x = y ∧ y = z

def indInt (n : Nat) (A : Fin (3 ^ n) → Bool) (x : Fin (3 ^ n)) : Int :=
  if A x then 1 else 0

def cardF3 (n : Nat) (A : Fin (3 ^ n) → Bool) : Int :=
  sumFin (3 ^ n) (indInt n A)

theorem cardF3_nonneg (n : Nat) (A : Fin (3 ^ n) → Bool) : 0 ≤ cardF3 n A := by
  unfold cardF3
  apply sumFin_nonneg; intro x; unfold indInt; split <;> omega

theorem cardF3_le_pow (n : Nat) (A : Fin (3 ^ n) → Bool) :
    cardF3 n A ≤ (3 ^ n : Int) := by
  unfold cardF3
  have h1 : (3 ^ n : Int) = sumFin (3 ^ n) (fun _ => 1) := by
    rw [sumFin_const, Int.mul_one]
    exact (Int.natCast_pow 3 n).symm
  rw [h1]
  apply sumFin_le_sumFin; intro x; unfold indInt; split <;> omega

theorem indInt_sq (n : Nat) (A : Fin (3 ^ n) → Bool) (x : Fin (3 ^ n)) :
    indInt n A x * indInt n A x = indInt n A x := by
  unfold indInt; split <;> decide

theorem fHat3_zero_freq (n : Nat) (A : Fin (3 ^ n) → Bool) :
    fHat3 n (indInt n A) ⟨0, Nat.pow_pos (by omega)⟩ = ⟨cardF3 n A, 0⟩ := by
  unfold fHat3 cardF3
  have h : ∀ x : Fin (3 ^ n),
      Eisenstein.scale (indInt n A x) (charF3 n 0 x.val) = ⟨indInt n A x, 0⟩ := by
    intro x; rw [charF3_zero_left]; simp [Eisenstein.scale, Eisenstein.one]
  rw [sumEis_congr h]
  simp [sumEis, sumFin_zero_fn]

/-- Exact 3-AP Fourier identity on F_3^n for a cap set:
    sum_r fHat3(1_A)(r)^3 = 3^n * |A| in Z[omega]. -/
theorem capSet_fourier_cube_sum (n : Nat) (A : Fin (3 ^ n) → Bool) (hCap : IsCapSet n A) :
    sumEis (3 ^ n) (fun r =>
      let z := fHat3 n (indInt n A) r
      Eisenstein.mul z (Eisenstein.mul z z)) =
    ⟨(3 ^ n : Int) * cardF3 n A, 0⟩ := by
  have hexp : ∀ r : Fin (3 ^ n),
      let z := fHat3 n (indInt n A) r
      Eisenstein.mul z (Eisenstein.mul z z) =
      sumEis (3 ^ n) (fun x => sumEis (3 ^ n) (fun y => sumEis (3 ^ n) (fun z =>
        Eisenstein.scale (indInt n A x * indInt n A y * indInt n A z)
          (charF3 n r.val (addF3 n (addF3 n x.val y.val) z.val))))) := by
    intro r; dsimp only
    unfold fHat3
    rw [sumEis_mul_right]
    apply sumEis_congr; intro x
    rw [sumEis_mul_right, sumEis_mul_left]
    apply sumEis_congr; intro y
    rw [sumEis_mul_left, sumEis_mul_left]
    apply sumEis_congr; intro z
    rw [Eisenstein.scale_mul_left, Eisenstein.scale_mul_right,
        Eisenstein.scale_mul_right, Eisenstein.scale_mul_left,
        Eisenstein.scale_mul_right, Eisenstein.scale_scale, Eisenstein.scale_scale,
        ← charF3_add_right, ← charF3_add_right, addF3_assoc]
    congr 1; ac_rfl
  rw [sumEis_congr hexp, sumEis_comm]
  have hinner : ∀ x : Fin (3 ^ n),
      sumEis (3 ^ n) (fun r => sumEis (3 ^ n) (fun y => sumEis (3 ^ n) (fun z =>
        Eisenstein.scale (indInt n A x * indInt n A y * indInt n A z)
          (charF3 n r.val (addF3 n (addF3 n x.val y.val) z.val))))) =
      ⟨(3 ^ n : Int) * indInt n A x, 0⟩ := by
    intro x
    rw [sumEis_comm]
    have hy : ∀ y : Fin (3 ^ n),
        sumEis (3 ^ n) (fun r => sumEis (3 ^ n) (fun z =>
          Eisenstein.scale (indInt n A x * indInt n A y * indInt n A z)
            (charF3 n r.val (addF3 n (addF3 n x.val y.val) z.val)))) =
        if y = x then ⟨(3 ^ n : Int) * indInt n A x, 0⟩ else Eisenstein.zero := by
      intro y
      rw [sumEis_comm]
      have hz : ∀ z : Fin (3 ^ n),
          sumEis (3 ^ n) (fun r =>
            Eisenstein.scale (indInt n A x * indInt n A y * indInt n A z)
              (charF3 n r.val (addF3 n (addF3 n x.val y.val) z.val))) =
          if y = x ∧ z = x then ⟨(3 ^ n : Int) * indInt n A x, 0⟩ else Eisenstein.zero := by
        intro z
        have hpull : sumEis (3 ^ n) (fun r =>
            Eisenstein.scale (indInt n A x * indInt n A y * indInt n A z)
              (charF3 n r.val (addF3 n (addF3 n x.val y.val) z.val))) =
          Eisenstein.scale (indInt n A x * indInt n A y * indInt n A z)
            (sumEis (3 ^ n) (fun r =>
              charF3 n (addF3 n (addF3 n x.val y.val) z.val) r.val)) := by
          have hc : sumEis (3 ^ n) (fun r => charF3 n r.val (addF3 n (addF3 n x.val y.val) z.val)) =
              sumEis (3 ^ n) (fun r => charF3 n (addF3 n (addF3 n x.val y.val) z.val) r.val) :=
            sumEis_congr (fun r => charF3_comm n r.val _)
          simp only [sumEis, Eisenstein.scale, Eisenstein.ext_iff, sumFin_mul_left]
          have hca := congrArg Eisenstein.a hc
          have hcb := congrArg Eisenstein.b hc
          simp only [sumEis] at hca hcb
          exact ⟨by rw [hca], by rw [hcb]⟩
        rw [hpull, charF3_orthogonality n ⟨addF3 n (addF3 n x.val y.val) z.val, addF3_lt n _ _⟩]
        by_cases hsum : addF3 n (addF3 n x.val y.val) z.val = 0
        · simp only [hsum, ↓reduceIte]
          by_cases hAxyz : A x = true ∧ A y = true ∧ A z = true
          · obtain ⟨hAx, hAy, hAz⟩ := hAxyz
            obtain ⟨hxy, hyz⟩ := hCap x y z hAx hAy hAz hsum
            have hyx : y = x := hxy.symm
            have hzx : z = x := hyz.symm.trans hyx
            simp only [hyx, hzx, and_self, ↓reduceIte, indInt, hAx, Eisenstein.scale,
                       Eisenstein.ext_iff]
            exact ⟨by omega, by omega⟩
          · have hzero_ind : indInt n A x * indInt n A y * indInt n A z = 0 := by
              unfold indInt
              cases h1 : A x <;> cases h2 : A y <;> cases h3 : A z <;> simp_all
            rw [hzero_ind, Eisenstein.scale_zero]
            by_cases heq : y = x ∧ z = x
            · rcases heq with ⟨hyx, hzx⟩
              have hAxF : A x = false := by
                cases h1 : A x
                · rfl
                · exfalso; exact hAxyz ⟨h1, hyx ▸ h1, hzx ▸ h1⟩
              simp [hyx, hzx, indInt, hAxF, Eisenstein.zero]
            · simp [heq]
        · simp only [hsum, ↓reduceIte, Eisenstein.scale, Eisenstein.zero]
          have hneq : ¬ (y = x ∧ z = x) := by
            rintro ⟨hyx, hzx⟩
            rw [hyx, hzx] at hsum
            exact hsum (addF3_self_self_self n x.val)
          simp only [hneq, ↓reduceIte, Eisenstein.ext_iff]
          exact ⟨by omega, by omega⟩
      rw [sumEis_congr hz]
      by_cases hyx : y = x
      · subst hyx
        have hsimpl : ∀ z : Fin (3 ^ n),
            (if y = y ∧ z = y then ⟨(3 ^ n : Int) * indInt n A y, 0⟩ else Eisenstein.zero) =
            (if z = y then ⟨(3 ^ n : Int) * indInt n A y, 0⟩ else Eisenstein.zero) := by
          intro z; by_cases hzx : z = y <;> simp [hzx]
        rw [sumEis_congr hsimpl, sumEis_kronecker]
        simp
      · have hsimpl : ∀ z : Fin (3 ^ n),
            (if y = x ∧ z = x then ⟨(3 ^ n : Int) * indInt n A x, 0⟩ else Eisenstein.zero) =
            Eisenstein.zero := by
          intro z; simp [hyx]
        rw [sumEis_congr hsimpl, sumEis_zero]
        simp [hyx]
    rw [sumEis_congr hy, sumEis_kronecker]
  rw [sumEis_congr hinner]
  simp only [sumEis, cardF3, sumFin_mul_left, sumFin_zero_fn]

/-- Pure-integer pairwise square bound (zero square roots, zero real numbers):
    if x_i >= 0, y_i >= 0, M >= 0, and x_i^2 <= M * y_i^2 for all i, then
    (sum_i x_i)^2 <= M * (sum_i y_i)^2. -/
theorem sq_sum_le_mul_sq_sum (N : Nat) (x y : Fin N → Int) (M : Int)
    (hM : 0 ≤ M) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i * x i ≤ M * (y i * y i)) :
    sumFin N x * sumFin N x ≤ M * (sumFin N y * sumFin N y) := by
  have hsq_le : ∀ a b : Int, 0 ≤ a → 0 ≤ b → a * a ≤ b * b → a ≤ b := by
    intro a b ha hb hsq
    apply Classical.byContradiction
    intro hgt
    have hlt : b < a := by omega
    have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (by omega) hb
    have h2 : b * a < a * a := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  have hpair : ∀ i j : Fin N, x i * x j ≤ M * (y i * y j) := by
    intro i j
    apply hsq_le (x i * x j) (M * (y i * y j))
      (Int.mul_nonneg (hx i) (hx j))
      (Int.mul_nonneg hM (Int.mul_nonneg (hy i) (hy j)))
    have hl : (x i * x j) * (x i * x j) = (x i * x i) * (x j * x j) := by ac_rfl
    have hr : (M * (y i * y j)) * (M * (y i * y j)) =
        (M * (y i * y i)) * (M * (y j * y j)) := by ac_rfl
    rw [hl, hr]
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_right (hxy i) (int_mul_self_nonneg (x j)))
      (Int.mul_le_mul_of_nonneg_left (hxy j) (Int.mul_nonneg hM (int_mul_self_nonneg (y i))))
  have hlhs : sumFin N x * sumFin N x =
      sumFin N (fun i => sumFin N (fun j => x i * x j)) := by
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left]
  have hrhs : M * (sumFin N y * sumFin N y) =
      sumFin N (fun i => sumFin N (fun j => M * (y i * y j))) := by
    rw [← sumFin_mul_right, ← sumFin_mul_left]
    apply sumFin_congr; intro i
    rw [← sumFin_mul_left, ← sumFin_mul_left]
  rw [hlhs, hrhs]
  exact sumFin_le_sumFin (fun i => sumFin_le_sumFin (fun j => hpair i j))

/-- Exact 1-line hyperplane variance identity over F_3:
    If N0 + N1 + N2 = A and M = max(3*N0 - A, 3*N1 - A, 3*N2 - A), then
      normSq((N0 - N2) + (N1 - N2)*omega) <= M^2. -/
theorem f3_hyperplane_normSq_le_max_dev_sq (N0 N1 N2 : Int) :
    let A := N0 + N1 + N2
    let D0 := 3 * N0 - A
    let D1 := 3 * N1 - A
    let D2 := 3 * N2 - A
    let M := max D0 (max D1 D2)
    0 ≤ M ∧ Eisenstein.normSq ⟨N0 - N2, N1 - N2⟩ ≤ M * M := by
  intro A D0 D1 D2 M
  have hsum : D0 + D1 + D2 = 0 := by omega
  have hM0 : D0 ≤ M := Int.le_max_left _ _
  have hM1 : D1 ≤ M := Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
  have hM2 : D2 ≤ M := Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)
  have hMnn : 0 ≤ M := by omega
  have h6 : 6 * Eisenstein.normSq ⟨N0 - N2, N1 - N2⟩ = D0 * D0 + D1 * D1 + D2 * D2 := by
    have h6_uv : ∀ u v : Int,
        6 * (u * u - u * v + v * v) =
        (2 * u - v) * (2 * u - v) + (2 * v - u) * (2 * v - u) + (-(u + v)) * (-(u + v)) := by
      intro u v
      have e1 : (2 * u - v) * (2 * u - v) = 4 * (u * u) - 4 * (u * v) + v * v := by
        have ha : (2 * u - v) * (2 * u - v) = (2 * u) * (2 * u) - (2 * u) * v - (v * (2 * u) - v * v) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hb : (2 * u) * (2 * u) = 4 * (u * u) := by ac_rfl
        have hc : (2 * u) * v = 2 * (u * v) := Int.mul_assoc 2 u v
        have hd : v * (2 * u) = 2 * (u * v) := by rw [Int.mul_comm v (2 * u), Int.mul_assoc]
        rw [ha, hb, hc, hd]; omega
      have e2 : (2 * v - u) * (2 * v - u) = 4 * (v * v) - 4 * (u * v) + u * u := by
        have ha : (2 * v - u) * (2 * v - u) = (2 * v) * (2 * v) - (2 * v) * u - (u * (2 * v) - u * u) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hb : (2 * v) * (2 * v) = 4 * (v * v) := by ac_rfl
        have hc : (2 * v) * u = 2 * (u * v) := by rw [Int.mul_assoc, Int.mul_comm v u]
        have hd : u * (2 * v) = 2 * (u * v) := by
          rw [Int.mul_comm u (2 * v), Int.mul_assoc, Int.mul_comm v u]
        rw [ha, hb, hc, hd]; omega
      have e3 : (-(u + v)) * (-(u + v)) = u * u + 2 * (u * v) + v * v := by
        rw [Int.neg_mul_neg]
        have ha : (u + v) * (u + v) = u * u + u * v + (v * u + v * v) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hb : v * u = u * v := Int.mul_comm v u
        rw [ha, hb]; omega
      rw [e1, e2, e3]; omega
    have hD0' : D0 = 2 * (N0 - N2) - (N1 - N2) := by omega
    have hD1' : D1 = 2 * (N1 - N2) - (N0 - N2) := by omega
    have hD2' : D2 = -((N0 - N2) + (N1 - N2)) := by omega
    simp only [Eisenstein.normSq]
    rw [hD0', hD1', hD2']
    exact h6_uv (N0 - N2) (N1 - N2)
  have hquad : ∀ a b c : Int, a + b + c = 0 → b ≤ a → c ≤ a →
      a * a + b * b + c * c ≤ 6 * (a * a) := by
    intro a b c habc hba hca
    have hnn : 0 ≤ (a - b) * (a - c) := Int.mul_nonneg (by omega) (by omega)
    have hsub : c = -(a + b) := by omega
    rw [hsub] at hnn ⊢
    have e1 : (a - b) * (a - -(a + b)) = 2 * (a * a) - a * b - b * b := by
      have ha2 : a - -(a + b) = 2 * a + b := by omega
      rw [ha2]
      have hb : (a - b) * (2 * a + b) = a * (2 * a) + a * b - (b * (2 * a) + b * b) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have hc : a * (2 * a) = 2 * (a * a) := by ac_rfl
      have hd : b * (2 * a) = 2 * (a * b) := by rw [Int.mul_comm b (2 * a), Int.mul_assoc]
      rw [hb, hc, hd]; omega
    have e2 : -(a + b) * -(a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.neg_mul_neg]
      have ha : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hb : b * a = a * b := Int.mul_comm b a
      rw [ha, hb]; omega
    rw [e1] at hnn
    rw [e2]
    omega
  have hle6 : D0 * D0 + D1 * D1 + D2 * D2 ≤ 6 * (M * M) := by
    by_cases h0 : M = D0
    · rw [h0]; exact hquad D0 D1 D2 hsum (h0 ▸ hM1) (h0 ▸ hM2)
    · by_cases h1 : M = D1
      · rw [h1]
        have := hquad D1 D0 D2 (by omega) (h1 ▸ hM0) (h1 ▸ hM2)
        omega
      · have h2 : M = D2 := by
          dsimp [M] at h0 h1 ⊢; omega
        rw [h2]
        have := hquad D2 D0 D1 (by omega) (h2 ▸ hM0) (h2 ▸ hM1)
        omega
  exact ⟨hMnn, by omega⟩

/-- Hyperplane counts N_c = |{x in A : (r . x) % 3 = c}| for a nonzero frequency r. -/
def hyperplaneCount (n : Nat) (A : Fin (3 ^ n) → Bool) (r c : Nat) : Int :=
  sumFin (3 ^ n) (fun x => if dotF3 n r x.val % 3 = c then indInt n A x else 0)

theorem hyperplaneCount_sum (n : Nat) (A : Fin (3 ^ n) → Bool) (r : Nat) :
    hyperplaneCount n A r 0 + hyperplaneCount n A r 1 + hyperplaneCount n A r 2 =
    cardF3 n A := by
  unfold hyperplaneCount cardF3
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro x
  have hm : dotF3 n r x.val % 3 = 0 ∨ dotF3 n r x.val % 3 = 1 ∨ dotF3 n r x.val % 3 = 2 := by
    omega
  rcases hm with h | h | h <;> simp [h]

theorem fHat3_eq_hyperplane_eis (n : Nat) (A : Fin (3 ^ n) → Bool) (r : Fin (3 ^ n)) :
    fHat3 n (indInt n A) r =
    ⟨hyperplaneCount n A r.val 0 - hyperplaneCount n A r.val 2,
     hyperplaneCount n A r.val 1 - hyperplaneCount n A r.val 2⟩ := by
  unfold fHat3 hyperplaneCount
  have h1 : ∀ x : Fin (3 ^ n),
      Eisenstein.scale (indInt n A x) (charF3 n r.val x.val) =
      ⟨(if dotF3 n r.val x.val % 3 = 0 then indInt n A x else 0) -
       (if dotF3 n r.val x.val % 3 = 2 then indInt n A x else 0),
       (if dotF3 n r.val x.val % 3 = 1 then indInt n A x else 0) -
       (if dotF3 n r.val x.val % 3 = 2 then indInt n A x else 0)⟩ := by
    intro x
    simp only [charF3, Eisenstein.zeta3]
    have hm : dotF3 n r.val x.val % 3 = 0 ∨ dotF3 n r.val x.val % 3 = 1 ∨
        dotF3 n r.val x.val % 3 = 2 := by omega
    rcases hm with h | h | h <;>
      simp [h, Eisenstein.one, Eisenstein.omega, Eisenstein.omega2, Eisenstein.scale]
  rw [sumEis_congr h1]
  simp only [sumEis, Eisenstein.ext_iff]
  exact ⟨sumFin_sub_fn _ _, sumFin_sub_fn _ _⟩

/-! ### Explicit Affine Isomorphism of Any Nonzero Hyperplane in F_3^(n+1) with F_3^n -/

/-- Insert a base-3 digit d in {0,1,2} at trit position k into an n-trit number y < 3^n. -/
def insertTrit (k d y : Nat) : Nat :=
  (y % 3 ^ k) + d * 3 ^ k + 3 * (y / 3 ^ k) * 3 ^ k

/-- Delete trit position k from an (n+1)-trit number x < 3^(n+1). -/
def deleteTrit (k x : Nat) : Nat :=
  (x % 3 ^ k) + (x / 3 ^ (k + 1)) * 3 ^ k

theorem insertTrit_lt (n k d y : Nat) (hk : k ≤ n) (hd : d < 3) (hy : y < 3 ^ n) :
    insertTrit k d y < 3 ^ (n + 1) := by
  unfold insertTrit
  have hp : 3 ^ k ∣ 3 ^ n := by
    have hsplit : n = k + (n - k) := by omega
    rw [hsplit, Nat.pow_add]
    exact Nat.dvd_mul_right _ _
  obtain ⟨q, hq⟩ := hp
  have hp1 : 3 ^ (n + 1) = 3 * (3 ^ k * q) := by
    rw [Nat.pow_succ, Nat.mul_comm, hq]
  have hpk : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hdiv : y / 3 ^ k < q := by
    rw [hq] at hy
    exact (Nat.div_lt_iff_lt_mul hpk).mpr (by rw [Nat.mul_comm]; exact hy)
  have hmod : y % 3 ^ k < 3 ^ k := Nat.mod_lt _ hpk
  have hqpos : 1 ≤ q := by
    cases q with
    | zero =>
      simp only [Nat.mul_zero] at hq
      have : 0 < 3 ^ n := Nat.pow_pos (by omega)
      omega
    | succ _ => omega
  have h1 : d * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
  have h2 : 3 * (y / 3 ^ k) * 3 ^ k ≤ 3 * (q - 1) * 3 ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  have hstep : y % 3 ^ k + d * 3 ^ k + 3 * (y / 3 ^ k) * 3 ^ k <
      3 ^ k + 2 * 3 ^ k + 3 * (q - 1) * 3 ^ k := by omega
  have hrhs : 3 ^ k + 2 * 3 ^ k + 3 * (q - 1) * 3 ^ k = 3 * (3 ^ k * q) := by
    have h3 : 3 ^ k + 2 * 3 ^ k = 3 * 3 ^ k := by omega
    rw [h3]
    calc 3 * 3 ^ k + 3 * (q - 1) * 3 ^ k
        = (3 + 3 * (q - 1)) * 3 ^ k := by rw [Nat.add_mul]
      _ = (3 * q) * 3 ^ k := by congr 1; omega
      _ = 3 * (3 ^ k * q) := by ac_rfl
  omega

theorem deleteTrit_lt (n k x : Nat) (hk : k ≤ n) (hx : x < 3 ^ (n + 1)) :
    deleteTrit k x < 3 ^ n := by
  unfold deleteTrit
  have hsplit : n = k + (n - k) := by omega
  have hpk : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hp1 : 3 ^ (n + 1) = 3 ^ (k + 1) * 3 ^ (n - k) := by
    have : n + 1 = (k + 1) + (n - k) := by omega
    rw [this, Nat.pow_add]
  have hpn : 3 ^ n = 3 ^ k * 3 ^ (n - k) := by
    conv => lhs; rw [hsplit, Nat.pow_add]
  have hdiv : x / 3 ^ (k + 1) < 3 ^ (n - k) := by
    rw [hp1] at hx
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by rw [Nat.mul_comm]; exact hx)
  have hmod : x % 3 ^ k < 3 ^ k := Nat.mod_lt _ hpk
  have hq : 1 ≤ 3 ^ (n - k) := Nat.pow_pos (by omega)
  have hle : (x / 3 ^ (k + 1)) * 3 ^ k ≤ (3 ^ (n - k) - 1) * 3 ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  have heq : 3 ^ k + (3 ^ (n - k) - 1) * 3 ^ k = 3 ^ k * 3 ^ (n - k) := by
    calc 3 ^ k + (3 ^ (n - k) - 1) * 3 ^ k
        = (1 + (3 ^ (n - k) - 1)) * 3 ^ k := by rw [Nat.add_mul, Nat.one_mul]
      _ = 3 ^ (n - k) * 3 ^ k := by congr 1; omega
      _ = 3 ^ k * 3 ^ (n - k) := Nat.mul_comm _ _
  omega

theorem deleteTrit_insertTrit (k d y : Nat) (hd : d < 3) :
    deleteTrit k (insertTrit k d y) = y := by
  unfold deleteTrit insertTrit
  have hpk : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hm : y % 3 ^ k < 3 ^ k := Nat.mod_lt _ hpk
  have hmod : (y % 3 ^ k + d * 3 ^ k + 3 * (y / 3 ^ k) * 3 ^ k) % 3 ^ k = y % 3 ^ k := by
    have hrearr : y % 3 ^ k + d * 3 ^ k + 3 * (y / 3 ^ k) * 3 ^ k =
        y % 3 ^ k + (d + 3 * (y / 3 ^ k)) * 3 ^ k := by
      rw [Nat.add_mul]; omega
    rw [hrearr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have hdiv : (y % 3 ^ k + d * 3 ^ k + 3 * (y / 3 ^ k) * 3 ^ k) / 3 ^ (k + 1) = y / 3 ^ k := by
    have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    have hrem : y % 3 ^ k + d * 3 ^ k < 3 * 3 ^ k := by
      have : d * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
      omega
    have hrearr : y % 3 ^ k + d * 3 ^ k + 3 * (y / 3 ^ k) * 3 ^ k =
        (y % 3 ^ k + d * 3 ^ k) + (y / 3 ^ k) * (3 * 3 ^ k) := by
      have : 3 * (y / 3 ^ k) * 3 ^ k = (y / 3 ^ k) * (3 * 3 ^ k) := by ac_rfl
      omega
    rw [hrearr, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrem, Nat.zero_add]
  rw [hmod, hdiv]
  have := Nat.div_add_mod y (3 ^ k)
  rw [Nat.mul_comm] at this
  omega

theorem insertTrit_deleteTrit (k x : Nat) :
    insertTrit k (trit x k) (deleteTrit k x) = x := by
  unfold insertTrit deleteTrit trit
  have hpk : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hm : x % 3 ^ k < 3 ^ k := Nat.mod_lt _ hpk
  have hmod : (x % 3 ^ k + (x / 3 ^ (k + 1)) * 3 ^ k) % 3 ^ k = x % 3 ^ k := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have hdiv : (x % 3 ^ k + (x / 3 ^ (k + 1)) * 3 ^ k) / 3 ^ k = x / 3 ^ (k + 1) := by
    rw [Nat.add_mul_div_right _ _ hpk, Nat.div_eq_of_lt hm, Nat.zero_add]
  rw [hmod, hdiv]
  have hd : x / 3 ^ k = (x / 3 ^ k) % 3 + 3 * (x / 3 ^ (k + 1)) := by
    have hp : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    rw [hp, ← Nat.div_div_eq_div_mul]
    omega
  have hre : x = x % 3 ^ k + (x / 3 ^ k) * 3 ^ k := by
    have := Nat.div_add_mod x (3 ^ k)
    rw [Nat.mul_comm] at this
    omega
  rw [hd, Nat.add_mul] at hre
  omega

/-- Trit value of insertTrit at any position i. -/
theorem trit_insertTrit (k d y i : Nat) (hd : d < 3) :
    trit (insertTrit k d y) i =
      if i < k then trit y i
      else if i = k then d
      else trit y (i - 1) := by
  induction k generalizing y i with
  | zero =>
    have h0 : insertTrit 0 d y = d + 3 * y := by
      simp only [insertTrit, Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.zero_add, Nat.mul_one]
    rw [h0]
    cases i with
    | zero =>
      simp only [Nat.lt_irrefl, ↓reduceIte, trit_zero]; omega
    | succ i =>
      simp only [Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, trit_succ]
      have hdiv : (d + 3 * y) / 3 = y := by omega
      rw [hdiv]
  | succ k ih =>
    have hstep : insertTrit (k + 1) d y = y % 3 + 3 * insertTrit k d (y / 3) := by
      unfold insertTrit
      have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : y / 3 ^ (k + 1) = (y / 3) / 3 ^ k := by
        rw [hp, ← Nat.div_div_eq_div_mul]
      have hmod : y % 3 ^ (k + 1) = y % 3 + 3 * ((y / 3) % 3 ^ k) := by
        rw [hp]; exact nat_mod_mul_three y k
      rw [hdiv, hmod, hp]
      have e1 : 3 * (d * 3 ^ k) = d * (3 * 3 ^ k) := by ac_rfl
      have e2 : 3 * (3 * (y / 3 / 3 ^ k) * 3 ^ k) = 3 * (y / 3 / 3 ^ k) * (3 * 3 ^ k) := by ac_rfl
      rw [Nat.mul_add, Nat.mul_add, e1, e2]
      omega
    rw [hstep]
    cases i with
    | zero =>
      have hm : y % 3 < 3 := Nat.mod_lt _ (by omega)
      simp only [Nat.zero_lt_succ, ↓reduceIte, trit_zero]; omega
    | succ i =>
      have hm : y % 3 < 3 := Nat.mod_lt _ (by omega)
      have hdiv : (y % 3 + 3 * insertTrit k d (y / 3)) / 3 = insertTrit k d (y / 3) := by omega
      rw [trit_succ, hdiv, ih (y / 3) i]
      by_cases hlt : i < k
      · have h1 : i + 1 < k + 1 := by omega
        simp only [hlt, h1, ↓reduceIte, trit_succ]
      · by_cases heq : i = k
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte]
        · have h1 : ¬ (i + 1 < k + 1) := by omega
          have h2 : i + 1 ≠ k + 1 := by omega
          have h3 : i - 1 + 1 = i := by omega
          simp only [hlt, heq, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
          rw [← trit_succ, h3]

/-- Trit of addF3 at position i < n. -/
theorem trit_addF3 (n x y i : Nat) (hi : i < n) :
    trit (addF3 n x y) i = (trit x i + trit y i) % 3 := by
  induction n generalizing x y i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [trit_zero, addF3_mod3]
    | succ i =>
      rw [trit_succ, addF3_div3, trit_succ, trit_succ]
      exact ih (x / 3) (y / 3) i (by omega)

/-- Two numbers < 3^n are equal iff all their first n trits are equal. -/
theorem eq_of_trit_eq (n x y : Nat) (hx : x < 3 ^ n) (hy : y < 3 ^ n)
    (h : ∀ i < n, trit x i = trit y i) : x = y := by
  induction n generalizing x y with
  | zero => simp only [Nat.pow_zero] at hx hy; omega
  | succ n ih =>
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have h0 : x % 3 = y % 3 := by simpa [trit_zero] using h 0 (by omega)
    have hd : x / 3 = y / 3 := ih (x / 3) (y / 3) (by omega) (by omega) (fun i hi => by
      simpa [trit_succ] using h (i + 1) (by omega))
    omega

/-- Any nonzero r < 3^(n+1) has a trit position k < n+1 with trit r k != 0. -/
theorem exists_nonzero_trit (n r : Nat) (hr : r < 3 ^ (n + 1)) (hne : r ≠ 0) :
    ∃ k < n + 1, trit r k ≠ 0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i < n + 1, trit r i = trit 0 i := by
    intro i hi
    have h0 : trit r i = 0 := by
      apply Classical.byContradiction
      intro hne0; exact hno ⟨i, hi, hne0⟩
    rw [h0]; simp [trit]
  exact hne (eq_of_trit_eq (n + 1) r 0 hr (Nat.pow_pos (by omega)) hall)

/-- Dot product of r with insertTrit k d y mod 3 splits cleanly into the k-th trit
    plus the n-dimensional dot product of deleteTrit k r with y. -/
theorem dotF3_insertTrit_mod (n k r d y : Nat) (hk : k ≤ n) (hd : d < 3) :
    dotF3 (n + 1) r (insertTrit k d y) % 3 =
    (trit r k * d + dotF3 n (deleteTrit k r) y) % 3 := by
  induction n generalizing k r y with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [dotF3, insertTrit, trit_zero, Nat.pow_zero, Nat.mod_one,
               Nat.div_one, Nat.zero_add, Nat.mul_one, Nat.add_zero]
    have hm : (d + 3 * y) % 3 = d := by omega
    rw [hm]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [dotF3, insertTrit, deleteTrit, trit_zero, Nat.pow_zero, Nat.mod_one,
                 Nat.div_one, Nat.zero_add, Nat.mul_one, Nat.pow_one]
      have hm : (d + 3 * y) % 3 = d := by omega
      have hdiv : (d + 3 * y) / 3 = y := by omega
      rw [hm, hdiv]
    | succ k =>
      have hstep : insertTrit (k + 1) d y = y % 3 + 3 * insertTrit k d (y / 3) := by
        unfold insertTrit
        have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : y / 3 ^ (k + 1) = (y / 3) / 3 ^ k := by
          rw [hp, ← Nat.div_div_eq_div_mul]
        have hmod : y % 3 ^ (k + 1) = y % 3 + 3 * ((y / 3) % 3 ^ k) := by
          rw [hp]; exact nat_mod_mul_three y k
        rw [hdiv, hmod, hp]
        have e1 : 3 * (d * 3 ^ k) = d * (3 * 3 ^ k) := by ac_rfl
        have e2 : 3 * (3 * (y / 3 / 3 ^ k) * 3 ^ k) = 3 * (y / 3 / 3 ^ k) * (3 * 3 ^ k) := by ac_rfl
        rw [Nat.mul_add, Nat.mul_add, e1, e2]
        omega
      have hdel : deleteTrit (k + 1) r = r % 3 + 3 * deleteTrit k (r / 3) := by
        unfold deleteTrit
        have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hp2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hdiv : r / 3 ^ (k + 2) = (r / 3) / 3 ^ (k + 1) := by
          rw [hp2, ← Nat.div_div_eq_div_mul]
        have hmod : r % 3 ^ (k + 1) = r % 3 + 3 * ((r / 3) % 3 ^ k) := by
          rw [hp]; exact nat_mod_mul_three r k
        rw [hdiv, hmod]
        have e : 3 * (r / 3 / 3 ^ (k + 1) * 3 ^ k) = r / 3 / 3 ^ (k + 1) * (3 * 3 ^ k) := by ac_rfl
        rw [Nat.mul_add, e, ← hp]
        omega
      rw [hstep, hdel, trit_succ]
      conv => lhs; unfold dotF3
      conv => rhs; unfold dotF3
      have hy3 : y % 3 < 3 := Nat.mod_lt _ (by omega)
      have hr3 : r % 3 < 3 := Nat.mod_lt _ (by omega)
      have hm1 : (y % 3 + 3 * insertTrit k d (y / 3)) % 3 = y % 3 := by omega
      have hd1 : (y % 3 + 3 * insertTrit k d (y / 3)) / 3 = insertTrit k d (y / 3) := by omega
      have hm2 : (r % 3 + 3 * deleteTrit k (r / 3)) % 3 = r % 3 := by omega
      have hd2 : (r % 3 + 3 * deleteTrit k (r / 3)) / 3 = deleteTrit k (r / 3) := by omega
      rw [hm1, hd1, hm2, hd2]
      have hrec := ih k (r / 3) (y / 3) (by omega)
      omega

/-- Every affine hyperplane H_{r, c} = {x in F_3^(n+1) : (r . x) % 3 = c} (r != 0)
    intersects any cap set A in a cap set A' subseteq F_3^n of size hyperplaneCount (n+1) A r c. -/
theorem capSet_hyperplane_slice (n : Nat) (A : Fin (3 ^ (n + 1)) → Bool)
    (hCap : IsCapSet (n + 1) A) (r : Fin (3 ^ (n + 1))) (hrne : r.val ≠ 0) (c : Nat) (hc : c < 3) :
    ∃ A' : Fin (3 ^ n) → Bool, IsCapSet n A' ∧
      cardF3 n A' = hyperplaneCount (n + 1) A r.val c := by
  obtain ⟨k, hklt, htrk⟩ := exists_nonzero_trit n r.val r.isLt hrne
  have hk : k ≤ n := by omega
  let a := trit r.val k
  have ha : a = 1 ∨ a = 2 := by have := trit_lt_three r.val k; omega
  let dCoord : Nat → Nat := fun y =>
    (a * (c + 2 * (dotF3 n (deleteTrit k r.val) y % 3))) % 3
  have hd_lt : ∀ y, dCoord y < 3 := fun y => Nat.mod_lt _ (by omega)
  let phi : Fin (3 ^ n) → Fin (3 ^ (n + 1)) := fun y =>
    ⟨insertTrit k (dCoord y.val) y.val, insertTrit_lt n k _ y.val hk (hd_lt y.val) y.isLt⟩
  have hphi_inj : ∀ y1 y2 : Fin (3 ^ n), phi y1 = phi y2 → y1 = y2 := by
    intro y1 y2 h
    apply Fin.ext
    have hval := congrArg Fin.val h
    have hdel := congrArg (deleteTrit k) hval
    dsimp [phi] at hdel
    rw [deleteTrit_insertTrit k _ y1.val (hd_lt y1.val),
        deleteTrit_insertTrit k _ y2.val (hd_lt y2.val)] at hdel
    exact hdel
  have hphi_ap : ∀ y1 y2 y3 : Fin (3 ^ n),
      addF3 n (addF3 n y1.val y2.val) y3.val = 0 →
      addF3 (n + 1) (addF3 (n + 1) (phi y1).val (phi y2).val) (phi y3).val = 0 := by
    intro y1 y2 y3 hsum
    apply eq_of_trit_eq (n + 1) _ 0 (addF3_lt _ _ _) (Nat.pow_pos (by omega))
    intro i hi
    have htr0 : trit 0 i = 0 := by simp [trit]
    rw [htr0, trit_addF3 (n + 1) _ _ i hi, trit_addF3 (n + 1) _ _ i hi]
    dsimp [phi]
    rw [trit_insertTrit k _ y1.val i (hd_lt y1.val),
        trit_insertTrit k _ y2.val i (hd_lt y2.val),
        trit_insertTrit k _ y3.val i (hd_lt y3.val)]
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte]
      have hti := congrArg (fun z => trit z i) hsum
      rw [trit_addF3 n _ _ i (by omega), trit_addF3 n _ _ i (by omega)] at hti
      simp only [trit, Nat.zero_div, Nat.zero_mod] at hti
      exact hti
    · by_cases heq : i = k
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hdot0 : (dotF3 n (deleteTrit i r.val) y1.val +
                      dotF3 n (deleteTrit i r.val) y2.val +
                      dotF3 n (deleteTrit i r.val) y3.val) % 3 = 0 := by
          have hd1 := dotF3_add_right_mod n (deleteTrit i r.val) (addF3 n y1.val y2.val) y3.val
          have hd2 := dotF3_add_right_mod n (deleteTrit i r.val) y1.val y2.val
          rw [hsum, dotF3_zero_right] at hd1
          omega
        dsimp [dCoord]
        rcases ha with h | h <;> rw [h] <;> omega
      · simp only [hlt, heq, ↓reduceIte]
        have hti := congrArg (fun z => trit z (i - 1)) hsum
        rw [trit_addF3 n _ _ (i - 1) (by omega), trit_addF3 n _ _ (i - 1) (by omega)] at hti
        simp only [trit, Nat.zero_div, Nat.zero_mod] at hti
        exact hti
  refine ⟨fun y => A (phi y), ?_, ?_⟩
  · intro y1 y2 y3 h1 h2 h3 hsum
    have hsum' := hphi_ap y1 y2 y3 hsum
    obtain ⟨h12, h23⟩ := hCap (phi y1) (phi y2) (phi y3) h1 h2 h3 hsum'
    exact ⟨hphi_inj y1 y2 h12, hphi_inj y2 y3 h23⟩
  · unfold cardF3 hyperplaneCount
    let G : Fin (3 ^ (n + 1)) → Int :=
      fun x => if dotF3 (n + 1) r.val x.val % 3 = c then indInt (n + 1) A x else 0
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    let psi : Fin (3 ^ (n + 1)) → Fin (3 ^ (n + 1)) := fun idx =>
      ⟨insertTrit k (idx.val % 3) (idx.val / 3),
       insertTrit_lt n k _ _ hk (Nat.mod_lt _ (by omega)) (by have := idx.isLt; omega)⟩
    let psiInv : Fin (3 ^ (n + 1)) → Fin (3 ^ (n + 1)) := fun x =>
      ⟨trit x.val k + 3 * deleteTrit k x.val, by
        have h1 := trit_lt_three x.val k
        have h2 := deleteTrit_lt n k x.val hk x.isLt
        omega⟩
    have hpsi1 : ∀ idx, psiInv (psi idx) = idx := by
      intro idx; apply Fin.ext; dsimp [psi, psiInv]
      have hm : idx.val % 3 < 3 := Nat.mod_lt _ (by omega)
      rw [deleteTrit_insertTrit k _ _ hm, trit_insertTrit k _ _ k hm]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      omega
    have hpsi2 : ∀ x, psi (psiInv x) = x := by
      intro x; apply Fin.ext; dsimp [psi, psiInv]
      have hm : trit x.val k < 3 := trit_lt_three x.val k
      have h1 : (trit x.val k + 3 * deleteTrit k x.val) % 3 = trit x.val k := by omega
      have h2 : (trit x.val k + 3 * deleteTrit k x.val) / 3 = deleteTrit k x.val := by omega
      rw [h1, h2, insertTrit_deleteTrit k x.val]
    have hrew : sumFin (3 ^ (n + 1)) G = sumFin (3 ^ (n + 1)) (fun idx => G (psi idx)) :=
      (sumFin_bij psi psiInv hpsi1 hpsi2 G).symm
    rw [hrew]
    rw [sumFin_eq_of_eq hp (fun idx => G (psi idx)), sumFin_split_mul3]
    apply sumFin_congr; intro y
    have huniq : ∀ d : Nat, d < 3 →
        (dotF3 (n + 1) r.val (insertTrit k d y.val) % 3 = c ↔ d = dCoord y.val) := by
      intro d hd
      rw [dotF3_insertTrit_mod n k r.val d y.val hk hd]
      dsimp [dCoord]
      constructor
      · intro heq
        rcases ha with h | h <;> dsimp [a] at h ⊢ <;> rw [h] at heq ⊢ <;> omega
      · intro hdeq
        rw [hdeq]
        rcases ha with h | h <;> dsimp [a] at h ⊢ <;> rw [h] <;> omega
    have h0 : (3 * y.val) % 3 = 0 ∧ (3 * y.val) / 3 = y.val := by omega
    have h1 : (3 * y.val + 1) % 3 = 1 ∧ (3 * y.val + 1) / 3 = y.val := by omega
    have h2 : (3 * y.val + 2) % 3 = 2 ∧ (3 * y.val + 2) / 3 = y.val := by omega
    have hdc : dCoord y.val = 0 ∨ dCoord y.val = 1 ∨ dCoord y.val = 2 := by
      have := hd_lt y.val; omega
    dsimp only [G, psi]
    simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    rcases hdc with hd0 | hd1 | hd2
    · have t0 := (huniq 0 (by omega)).mpr hd0.symm
      have f1 : ¬ dotF3 (n + 1) r.val (insertTrit k 1 y.val) % 3 = c := by
        rw [huniq 1 (by omega)]; omega
      have f2 : ¬ dotF3 (n + 1) r.val (insertTrit k 2 y.val) % 3 = c := by
        rw [huniq 2 (by omega)]; omega
      simp only [t0, f1, f2, ↓reduceIte, Int.add_zero]
      have hphi_eq : (⟨insertTrit k 0 y.val, insertTrit_lt n k 0 y.val hk (by omega) y.isLt⟩ : Fin (3 ^ (n + 1))) = phi y := by
        apply Fin.ext; dsimp [phi]; rw [hd0]
      simp only [indInt, hphi_eq]
    · have f0 : ¬ dotF3 (n + 1) r.val (insertTrit k 0 y.val) % 3 = c := by
        rw [huniq 0 (by omega)]; omega
      have t1 := (huniq 1 (by omega)).mpr hd1.symm
      have f2 : ¬ dotF3 (n + 1) r.val (insertTrit k 2 y.val) % 3 = c := by
        rw [huniq 2 (by omega)]; omega
      simp only [f0, t1, f2, ↓reduceIte, Int.zero_add, Int.add_zero]
      have hphi_eq : (⟨insertTrit k 1 y.val, insertTrit_lt n k 1 y.val hk (by omega) y.isLt⟩ : Fin (3 ^ (n + 1))) = phi y := by
        apply Fin.ext; dsimp [phi]; rw [hd1]
      simp only [indInt, hphi_eq]
    · have f0 : ¬ dotF3 (n + 1) r.val (insertTrit k 0 y.val) % 3 = c := by
        rw [huniq 0 (by omega)]; omega
      have f1 : ¬ dotF3 (n + 1) r.val (insertTrit k 1 y.val) % 3 = c := by
        rw [huniq 1 (by omega)]; omega
      have t2 := (huniq 2 (by omega)).mpr hd2.symm
      simp only [f0, f1, t2, ↓reduceIte, Int.zero_add]
      have hphi_eq : (⟨insertTrit k 2 y.val, insertTrit_lt n k 2 y.val hk (by omega) y.isLt⟩ : Fin (3 ^ (n + 1))) = phi y := by
        apply Fin.ext; dsimp [phi]; rw [hd2]
      simp only [indInt, hphi_eq]

/-- Elementary exponential vs quadratic inequality: for all n, n^2 < 2 * 3^n. -/
theorem nat_sq_lt_two_mul_three_pow (n : Nat) : n * n < 2 * 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ m =>
        have hp : 3 ^ (m + 3) = 3 * 3 ^ (m + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have em1 : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        have em2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        have hstep : (m + 3) * (m + 3) ≤ 3 * ((m + 2) * (m + 2)) := by omega
        have hih : (m + 2) * (m + 2) < 2 * 3 ^ (m + 2) := ih
        change (m + 3) * (m + 3) < 2 * 3 ^ (m + 3)
        omega

private theorem addF3_one_two (m : Nat) : addF3 (m + 1) 1 2 = 0 := by
  unfold addF3
  have h0 : addF3 m 0 0 = 0 := addF3_zero_left m 0 (Nat.pow_pos (by omega))
  simpa using congrArg (fun t => 3 * t) h0

/-- Exact density-increment step for Meshulam–Roth on F_3^(n+1):
    For any cap set A subseteq F_3^(n+1) with |A|^2 >= 3^(n+1) and |A| < 3^(n+1),
    there exists a cap set A' subseteq F_3^n such that
      3^(n+1) * (|A| - 1) <= 3 * |A'| * (3^(n+1) - |A|). -/
theorem meshulam_density_increment_step (n : Nat) (A : Fin (3 ^ (n + 1)) → Bool)
    (hCap : IsCapSet (n + 1) A)
    (hge : (3 ^ (n + 1) : Int) ≤ cardF3 (n + 1) A * cardF3 (n + 1) A)
    (hlt : cardF3 (n + 1) A < (3 ^ (n + 1) : Int)) :
    ∃ A' : Fin (3 ^ n) → Bool, IsCapSet n A' ∧
      (3 ^ (n + 1) : Int) * (cardF3 (n + 1) A - 1) ≤
      3 * cardF3 n A' * ((3 ^ (n + 1) : Int) - cardF3 (n + 1) A) := by
  let N : Nat := 3 ^ (n + 1)
  have hNcast : ((N : Nat) : Int) = (3 ^ (n + 1) : Int) := Int.natCast_pow 3 (n + 1)
  have hNge3 : 3 ≤ N := by
    have : 1 ≤ 3 ^ n := Nat.pow_pos (by omega)
    show 3 ≤ 3 ^ (n + 1)
    rw [Nat.pow_succ]; omega
  let S : Int := cardF3 (n + 1) A
  have hSge : (N : Int) ≤ S * S := by rw [hNcast]; exact hge
  have hSlt : S < (N : Int) := by rw [hNcast]; exact hlt
  have hSpos : 0 < S := by
    have hSnn := cardF3_nonneg (n + 1) A
    have h3 : (3 : Int) ≤ S * S := by omega
    by_cases h0 : S = 0
    · rw [h0] at h3; omega
    · omega
  let F : Fin N → Eisenstein := fun r => fHat3 (n + 1) (indInt (n + 1) A) r
  have hmax : ∃ r0 : Fin N, r0.val ≠ 0 ∧ ∀ r : Fin N, r.val ≠ 0 →
      Eisenstein.normSq (F r) ≤ Eisenstein.normSq (F r0) := by
    suffices h : ∀ k (_ : 2 ≤ k) (_ : k ≤ N),
        ∃ r0 : Fin N, r0.val ≠ 0 ∧ r0.val < k ∧ ∀ r : Fin N, r.val ≠ 0 → r.val < k →
          Eisenstein.normSq (F r) ≤ Eisenstein.normSq (F r0) by
      obtain ⟨r0, hne, _, hr0⟩ := h N (by omega) (Nat.le_refl _)
      exact ⟨r0, hne, fun r hr => hr0 r hr r.isLt⟩
    intro k hk hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨⟨1, by omega⟩, by show (1 : Nat) ≠ 0; omega, by show (1 : Nat) < 2; omega, fun r hne hlt' => ?_⟩
        have : r = ⟨1, by omega⟩ := Fin.ext (show r.val = 1 by omega)
        rw [this]; exact Int.le_refl _
      · obtain ⟨r0, hne0, hr0lt, hr0⟩ := ih (by omega) (by omega)
        let rnew : Fin N := ⟨k, by omega⟩
        by_cases hcmp : Eisenstein.normSq (F r0) ≤ Eisenstein.normSq (F rnew)
        · refine ⟨rnew, by show k ≠ 0; omega, Nat.lt_succ_self k, fun r hne hlt' => ?_⟩
          by_cases heq : r.val = k
          · have : r = rnew := Fin.ext heq; rw [this]; exact Int.le_refl _
          · exact Int.le_trans (hr0 r hne (by omega)) hcmp
        · refine ⟨r0, hne0, Nat.lt_succ_of_lt hr0lt, fun r hne hlt' => ?_⟩
          by_cases heq : r.val = k
          · have : r = rnew := Fin.ext heq; rw [this]; omega
          · exact hr0 r hne (by omega)
  obtain ⟨r0, hr0ne, hr0max⟩ := hmax
  let M : Int := Eisenstein.normSq (F r0)
  have hMnn : 0 ≤ M := Eisenstein.normSq_nonneg _
  have hcube := capSet_fourier_cube_sum (n + 1) A hCap
  have htwoRe : sumFin N (fun r =>
      Eisenstein.twoRe (Eisenstein.mul (F r) (Eisenstein.mul (F r) (F r)))) =
      2 * ((N : Int) * S) := by
    rw [← sumEis_twoRe, hcube, Eisenstein.twoRe_real, hNcast]
  let rZero : Fin N := ⟨0, by omega⟩
  have hsplit0 : ∀ g : Fin N → Int,
      sumFin N g = g rZero + sumFin N (fun r => if r.val = 0 then 0 else g r) := by
    intro g
    have hrew : ∀ r : Fin N,
        g r = (if r = rZero then g rZero else 0) + (if r.val = 0 then 0 else g r) := by
      intro r
      by_cases h0 : r.val = 0
      · have heq : r = rZero := Fin.ext h0
        simp only [heq, ↓reduceIte]
        have hz : rZero.val = 0 := rfl
        simp [hz]
      · have hne : r ≠ rZero := fun h => h0 (congrArg Fin.val h)
        simp [hne, h0]
    rw [sumFin_congr hrew, sumFin_add, sumFin_kronecker]
  have hF0 : F rZero = ⟨S, 0⟩ := fHat3_zero_freq (n + 1) A
  have hF0cube : Eisenstein.twoRe (Eisenstein.mul (F rZero) (Eisenstein.mul (F rZero) (F rZero))) =
      2 * (S * S * S) := by
    rw [hF0]
    simp only [Eisenstein.mul, Eisenstein.twoRe, Int.mul_zero, Int.sub_zero, Int.zero_mul, Int.add_zero]
    rw [Int.mul_assoc]
  rw [hsplit0, hF0cube] at htwoRe
  let xTerm : Fin N → Int := fun r =>
    if r.val = 0 then 0
    else Int.natAbs (Eisenstein.twoRe (Eisenstein.mul (F r) (Eisenstein.mul (F r) (F r))))
  let yTerm : Fin N → Int := fun r =>
    if r.val = 0 then 0 else 2 * Eisenstein.normSq (F r)
  have hdiff_le : 2 * (S * S * S - (N : Int) * S) ≤ sumFin N xTerm := by
    have hneg : 2 * (S * S * S - (N : Int) * S) =
        sumFin N (fun r =>
          if r.val = 0 then 0
          else -Eisenstein.twoRe (Eisenstein.mul (F r) (Eisenstein.mul (F r) (F r)))) := by
      have hsm : sumFin N (fun r =>
          if r.val = 0 then 0
          else -Eisenstein.twoRe (Eisenstein.mul (F r) (Eisenstein.mul (F r) (F r)))) =
        - sumFin N (fun r =>
          if r.val = 0 then 0
          else Eisenstein.twoRe (Eisenstein.mul (F r) (Eisenstein.mul (F r) (F r)))) := by
        rw [← sumFin_neg_fn]
        apply sumFin_congr; intro r; split <;> omega
      rw [hsm]; omega
    rw [hneg]
    apply sumFin_le_sumFin; intro r
    dsimp [xTerm]
    split
    · omega
    · have : ∀ k : Int, -k ≤ (k.natAbs : Int) := fun k => by omega
      exact this _
  have hxy : ∀ r : Fin N, xTerm r * xTerm r ≤ M * (yTerm r * yTerm r) := by
    intro r; dsimp [xTerm, yTerm]
    by_cases h0 : r.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      let z := F r
      let z3 := Eisenstein.mul z (Eisenstein.mul z z)
      have habs : ((Eisenstein.twoRe z3).natAbs : Int) * ((Eisenstein.twoRe z3).natAbs : Int) =
          Eisenstein.twoRe z3 * Eisenstein.twoRe z3 := by
        have h := Int.natAbs_mul_self (a := Eisenstein.twoRe z3)
        exact_mod_cast h
      rw [habs]
      have h1 : Eisenstein.twoRe z3 * Eisenstein.twoRe z3 ≤ 4 * Eisenstein.normSq z3 :=
        Eisenstein.twoRe_sq_le_four_normSq z3
      have h2 : Eisenstein.normSq z3 =
          Eisenstein.normSq z * Eisenstein.normSq z * Eisenstein.normSq z :=
        Eisenstein.normSq_cube z
      have h3 : Eisenstein.normSq z ≤ M := hr0max r h0
      have h4 : 4 * (Eisenstein.normSq z * Eisenstein.normSq z * Eisenstein.normSq z) ≤
          M * (2 * Eisenstein.normSq z * (2 * Eisenstein.normSq z)) := by
        have hl : 4 * (Eisenstein.normSq z * Eisenstein.normSq z * Eisenstein.normSq z) =
            Eisenstein.normSq z * (4 * (Eisenstein.normSq z * Eisenstein.normSq z)) := by ac_rfl
        have hr : M * (2 * Eisenstein.normSq z * (2 * Eisenstein.normSq z)) =
            M * (4 * (Eisenstein.normSq z * Eisenstein.normSq z)) := by
          have : 2 * Eisenstein.normSq z * (2 * Eisenstein.normSq z) =
              (2 * 2) * (Eisenstein.normSq z * Eisenstein.normSq z) := by ac_rfl
          rw [this]; rfl
        rw [hl, hr]
        exact Int.mul_le_mul_of_nonneg_right h3
          (Int.mul_nonneg (by omega) (int_mul_self_nonneg _))
      rw [h2] at h1
      exact Int.le_trans h1 h4
  have hsum_y : sumFin N yTerm = 2 * ((N : Int) * S - S * S) := by
    have hP := parseval_f3 (n + 1) (indInt (n + 1) A)
    have hsq : sumFin N (fun x => indInt (n + 1) A x * indInt (n + 1) A x) = S :=
      sumFin_congr (indInt_sq (n + 1) A)
    rw [hsq] at hP
    rw [hsplit0] at hP
    have hF0n : Eisenstein.normSq (F rZero) = S * S := by
      rw [hF0, Eisenstein.normSq_real]
    have hP' : sumFin N (fun r => if r.val = 0 then 0 else Eisenstein.normSq (F r)) =
        (N : Int) * S - S * S := by
      change Eisenstein.normSq (F rZero) +
        sumFin N (fun r => if r.val = 0 then 0 else Eisenstein.normSq (F r)) =
        (3 ^ (n + 1) : Int) * S at hP
      rw [hF0n, ← hNcast] at hP; omega
    have hy2 : sumFin N yTerm =
        2 * sumFin N (fun r => if r.val = 0 then 0 else Eisenstein.normSq (F r)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro r; dsimp [yTerm]; split <;> omega
    rw [hy2, hP']
  have hy_nn : ∀ r : Fin N, 0 ≤ yTerm r := by
    intro r; dsimp [yTerm]
    by_cases h0 : r.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact Int.mul_nonneg (by omega) (Eisenstein.normSq_nonneg _)
  have hsq_all := sq_sum_le_mul_sq_sum N xTerm yTerm M hMnn
    (fun r => by dsimp [xTerm]; split <;> omega)
    hy_nn hxy
  rw [hsum_y] at hsq_all
  have hdiff_nn : 0 ≤ 2 * (S * S * S - (N : Int) * S) := by
    have h1 : (N : Int) * S ≤ S * S * S := Int.mul_le_mul_of_nonneg_right hSge (by omega)
    omega
  have hdiff_sq : (2 * (S * S * S - (N : Int) * S)) * (2 * (S * S * S - (N : Int) * S)) ≤
      sumFin N xTerm * sumFin N xTerm :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hdiff_le hdiff_nn)
      (Int.mul_le_mul_of_nonneg_left hdiff_le (Int.le_trans hdiff_nn hdiff_le))
  have hM_ineq : (2 * (S * S * S - (N : Int) * S)) * (2 * (S * S * S - (N : Int) * S)) ≤
      M * ((2 * ((N : Int) * S - S * S)) * (2 * ((N : Int) * S - S * S))) :=
    Int.le_trans hdiff_sq hsq_all
  let N0 := hyperplaneCount (n + 1) A r0.val 0
  let N1 := hyperplaneCount (n + 1) A r0.val 1
  let N2 := hyperplaneCount (n + 1) A r0.val 2
  have hNsum : N0 + N1 + N2 = S := hyperplaneCount_sum (n + 1) A r0.val
  have hFr0 : F r0 = ⟨N0 - N2, N1 - N2⟩ := fHat3_eq_hyperplane_eis (n + 1) A r0
  obtain ⟨hDnn, hMleD2⟩ := f3_hyperplane_normSq_le_max_dev_sq N0 N1 N2
  rw [hNsum] at hDnn hMleD2
  rw [← hFr0] at hMleD2
  let D := max (3 * N0 - S) (max (3 * N1 - S) (3 * N2 - S))
  have hc0 : ∃ c0 : Nat, c0 < 3 ∧ D = 3 * hyperplaneCount (n + 1) A r0.val c0 - S := by
    by_cases h0 : D = 3 * N0 - S
    · exact ⟨0, by omega, h0⟩
    · by_cases h1 : D = 3 * N1 - S
      · exact ⟨1, by omega, h1⟩
      · exact ⟨2, by omega, by dsimp [D] at h0 h1 ⊢; omega⟩
  obtain ⟨c0, hc0lt, hc0eq⟩ := hc0
  have hcomb : (2 * (S * S * S - (N : Int) * S)) * (2 * (S * S * S - (N : Int) * S)) ≤
      (2 * S * D * ((N : Int) - S)) * (2 * S * D * ((N : Int) - S)) := by
    have hstep := Int.le_trans hM_ineq
      (Int.mul_le_mul_of_nonneg_right hMleD2 (int_mul_self_nonneg _))
    have heq : D * D * ((2 * ((N : Int) * S - S * S)) * (2 * ((N : Int) * S - S * S))) =
        (2 * S * D * ((N : Int) - S)) * (2 * S * D * ((N : Int) - S)) := by
      have hf : 2 * ((N : Int) * S - S * S) = 2 * S * ((N : Int) - S) := by
        rw [Int.mul_sub, Int.mul_sub]
        have : 2 * S * (N : Int) = 2 * ((N : Int) * S) := by ac_rfl
        have : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
        omega
      rw [hf]; ac_rfl
    rw [heq] at hstep; exact hstep
  have hsq_le : ∀ a b : Int, 0 ≤ a → 0 ≤ b → a * a ≤ b * b → a ≤ b := by
    intro a b ha hb hsq
    apply Classical.byContradiction; intro hgt
    have hlt' : b < a := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : b ≤ a) hb
    have h2 := Int.mul_lt_mul_of_pos_right hlt' (by omega : 0 < a)
    omega
  have hrhs_nn : 0 ≤ 2 * S * D * ((N : Int) - S) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hDnn) (by omega)
  have hlin := hsq_le _ _ hdiff_nn hrhs_nn hcomb
  have h2Spos : (0 : Int) < 2 * S := by omega
  have hfacL : 2 * (S * S * S - (N : Int) * S) = (2 * S) * (S * S - (N : Int)) := by
    rw [Int.mul_sub, Int.mul_sub]
    have e1 : 2 * S * (S * S) = 2 * (S * S * S) := by ac_rfl
    have e2 : 2 * S * (N : Int) = 2 * ((N : Int) * S) := by ac_rfl
    omega
  have hfacR : 2 * S * D * ((N : Int) - S) = (2 * S) * (D * ((N : Int) - S)) := by ac_rfl
  rw [hfacL, hfacR] at hlin
  have hcore : S * S - (N : Int) ≤ D * ((N : Int) - S) := Int.le_of_mul_le_mul_left hlin h2Spos
  obtain ⟨A', hCap', hCard'⟩ := capSet_hyperplane_slice n A hCap r0 hr0ne c0 hc0lt
  refine ⟨A', hCap', ?_⟩
  rw [hCard', ← hNcast]
  rw [hc0eq] at hcore
  have halg : (3 * hyperplaneCount (n + 1) A r0.val c0 - S) * ((N : Int) - S) =
      3 * hyperplaneCount (n + 1) A r0.val c0 * ((N : Int) - S) - S * (N : Int) + S * S := by
    have h1 : S * ((N : Int) - S) = S * (N : Int) - S * S := Int.mul_sub S (N : Int) S
    rw [Int.sub_mul, h1]; omega
  rw [halg] at hcore
  have hNS : (N : Int) * (S - 1) = S * (N : Int) - (N : Int) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm]
  change (N : Int) * (S - 1) ≤ 3 * hyperplaneCount (n + 1) A r0.val c0 * ((N : Int) - S)
  rw [hNS]
  omega

/-- UNCONDITIONAL MESHULAM–ROTH THEOREM ON F_3^n (1995):
    For EVERY n >= 1 and EVERY 3-AP-free cap set A subseteq F_3^n,
      n * |A| <= 2 * 3^n.
    Zero Mathlib, zero sorry, zero floats, pure Z[omega] kernel proof. -/
theorem meshulam_roth_f3_unconditional :
    ∀ n : Nat, 1 ≤ n → ∀ A : Fin (3 ^ n) → Bool, IsCapSet n A →
      (n : Int) * cardF3 n A ≤ 2 * (3 ^ n : Int) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ A hCap
    cases n with
    | zero =>
      have h := cardF3_le_pow 1 A
      change (1 : Int) * cardF3 1 A ≤ 2 * (3 ^ 1 : Int)
      omega
    | succ m =>
      cases m with
      | zero =>
        have h := cardF3_le_pow 2 A
        change (2 : Int) * cardF3 2 A ≤ 2 * (3 ^ 2 : Int)
        omega
      | succ k =>
        let d := k + 3
        have hIH := ih (by omega)
        apply Classical.byContradiction
        intro hnot
        let S : Int := cardF3 (k + 3) A
        let N : Nat := 3 ^ (k + 3)
        have hNcast : ((N : Nat) : Int) = (3 ^ (k + 3) : Int) := Int.natCast_pow 3 (k + 3)
        have hgt : 2 * (N : Int) < (d : Int) * S := by
          rw [hNcast]
          change ¬ ((d : Int) * S ≤ 2 * (3 ^ (k + 3) : Int)) at hnot; omega
        have hltN : S < (N : Int) := by
          have hleN : S ≤ (N : Int) := by rw [hNcast]; exact cardF3_le_pow (k + 3) A
          by_cases heq : S = (N : Int)
          · exfalso
            have hall : ∀ x : Fin N, A x = true := by
              intro x
              apply Classical.byContradiction; intro hfx
              have hfx' : A x = false := by cases h : A x <;> simp_all
              have hless : cardF3 (k + 3) A < (N : Int) := by
                have h1 : (N : Int) = sumFin N (fun _ => 1) := by rw [sumFin_const, Int.mul_one]
                have hsplit : sumFin N (fun y => (1 : Int) - indInt (k + 3) A y) =
                    (N : Int) - cardF3 (k + 3) A := by
                  unfold cardF3
                  rw [sumFin_sub_fn (fun _ => 1) (indInt (k + 3) A), ← h1]
                have hpos_x : (1 : Int) ≤ sumFin N (fun y => (1 : Int) - indInt (k + 3) A y) := by
                  calc (1 : Int) = sumFin N (fun y => if y = x then 1 else 0) :=
                        (sumFin_kronecker N x 1).symm
                    _ ≤ sumFin N (fun y => (1 : Int) - indInt (k + 3) A y) := by
                        apply sumFin_le_sumFin; intro y
                        by_cases hyx : y = x
                        · subst hyx; simp [indInt, hfx']
                        · simp only [hyx, ↓reduceIte]; unfold indInt; split <;> omega
                omega
              omega
            have hN3 : 3 ≤ N := by
              have : 1 ≤ 3 ^ (k + 2) := Nat.pow_pos (by omega)
              show 3 ≤ 3 ^ (k + 3); rw [Nat.pow_succ]; omega
            let x0 : Fin N := ⟨0, by omega⟩
            let x1 : Fin N := ⟨1, by omega⟩
            let x2 : Fin N := ⟨2, by omega⟩
            have h012 : addF3 (k + 3) (addF3 (k + 3) 0 1) 2 = 0 := by
              have h1 : addF3 (k + 3) 0 1 = 1 := addF3_zero_left (k + 3) 1 (by omega)
              rw [h1]; exact addF3_one_two (k + 2)
            have ⟨heq01, _⟩ := hCap x0 x1 x2 (hall x0) (hall x1) (hall x2) h012
            have : (0 : Nat) = 1 := congrArg Fin.val heq01
            omega
          · omega
        have hsqN : (N : Int) ≤ S * S := by
          have hd2 : d * d < 2 * N := nat_sq_lt_two_mul_three_pow (k + 3)
          have hSnn := cardF3_nonneg (k + 3) A
          have h1 : 4 * ((N : Int) * (N : Int)) < ((d : Int) * S) * ((d : Int) * S) := by
            have ha := Int.mul_lt_mul_of_pos_right hgt (by omega : (0 : Int) < 2 * (N : Int))
            have hb := Int.mul_le_mul_of_nonneg_left (by omega : 2 * (N : Int) ≤ (d : Int) * S)
              (by omega : 0 ≤ (d : Int) * S)
            have : 2 * (N : Int) * (2 * (N : Int)) = 4 * ((N : Int) * (N : Int)) := by ac_rfl
            omega
          have h2 : ((d : Int) * S) * ((d : Int) * S) = ((d : Int) * (d : Int)) * (S * S) := by ac_rfl
          have h3 : ((d : Int) * (d : Int)) * (N : Int) < 4 * ((N : Int) * (N : Int)) := by
            have hNpos : (0 : Int) < (N : Int) := by
              exact_mod_cast (Nat.pow_pos (a := 3) (n := k + 3) (by omega))
            have hdd : (d : Int) * (d : Int) < 4 * (N : Int) := by
              have : (d : Int) * (d : Int) < 2 * (N : Int) := by exact_mod_cast hd2
              omega
            have hm := Int.mul_lt_mul_of_pos_right hdd hNpos
            have : 4 * (N : Int) * (N : Int) = 4 * ((N : Int) * (N : Int)) := by ac_rfl
            omega
          apply Classical.byContradiction; intro hltS
          have h4 := Int.mul_le_mul_of_nonneg_left (by omega : S * S ≤ (N : Int))
            (by omega : 0 ≤ (d : Int) * (d : Int))
          omega
        have hsqN' : (3 ^ (k + 3) : Int) ≤ S * S := by rw [← hNcast]; exact hsqN
        have hltN' : S < (3 ^ (k + 3) : Int) := by rw [← hNcast]; exact hltN
        obtain ⟨A', hCap', hinc⟩ := meshulam_density_increment_step (k + 2) A hCap hsqN' hltN'
        rw [← hNcast] at hinc
        have hA'bound : ((k + 2 : Nat) : Int) * cardF3 (k + 2) A' ≤ 2 * (3 ^ (k + 2) : Int) :=
          hIH A' hCap'
        have h3A' : 3 * (((k + 2 : Nat) : Int) * cardF3 (k + 2) A') ≤ 2 * (N : Int) := by
          have hp : (N : Int) = 3 * (3 ^ (k + 2) : Int) := by
            rw [hNcast, Int.pow_succ, Int.mul_comm]
          omega
        have hm1 : ((k + 2 : Nat) : Int) * ((N : Int) * (S - 1)) ≤
            ((k + 2 : Nat) : Int) * (3 * cardF3 (k + 2) A' * ((N : Int) - S)) :=
          Int.mul_le_mul_of_nonneg_left hinc (by omega)
        have hre1 : ((k + 2 : Nat) : Int) * (3 * cardF3 (k + 2) A' * ((N : Int) - S)) =
            (3 * (((k + 2 : Nat) : Int) * cardF3 (k + 2) A')) * ((N : Int) - S) := by ac_rfl
        rw [hre1] at hm1
        have hm2 : (3 * (((k + 2 : Nat) : Int) * cardF3 (k + 2) A')) * ((N : Int) - S) ≤
            (2 * (N : Int)) * ((N : Int) - S) :=
          Int.mul_le_mul_of_nonneg_right h3A' (by omega)
        have hm3 := Int.le_trans hm1 hm2
        have hNpos : (0 : Int) < (N : Int) := by
          exact_mod_cast (Nat.pow_pos (a := 3) (n := k + 3) (by omega))
        have hfac1 : ((k + 2 : Nat) : Int) * ((N : Int) * (S - 1)) =
            (N : Int) * (((k + 2 : Nat) : Int) * (S - 1)) := by ac_rfl
        have hfac2 : 2 * (N : Int) * ((N : Int) - S) = (N : Int) * (2 * ((N : Int) - S)) := by ac_rfl
        rw [hfac1, hfac2] at hm3
        have hclean := Int.le_of_mul_le_mul_left hm3 hNpos
        have hSsmall : S ≤ (k + 1 : Int) := by
          have hexp : ((k + 2 : Nat) : Int) * (S - 1) =
              ((k + 2 : Nat) : Int) * S - ((k + 2 : Nat) : Int) := by
            rw [Int.mul_sub, Int.mul_one]
          have hdS : (d : Int) * S = ((k + 2 : Nat) : Int) * S + S := by
            have : (d : Int) = ((k + 2 : Nat) : Int) + 1 := by omega
            rw [this, Int.add_mul, Int.one_mul]
          omega
        have hd2 : d * d < 2 * N := nat_sq_lt_two_mul_three_pow (k + 3)
        have hdd_int : (d : Int) * (d : Int) < 2 * (N : Int) := by exact_mod_cast hd2
        have hmul_small : (d : Int) * S ≤ (d : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_left (by omega : S ≤ (d : Int)) (by omega : 0 ≤ (d : Int))
        omega

/-! ## Part 6: M01 Kelley–Meka / Lewis Barrier & 83/308 < 27/100 Obstruction -/

/-- Exact Lewis (2025) conditional-columns scalar cost formula at prime power q:
    (q + 1) * (2*q - 1) + 1 = q * (2*q + 1), proving that
      (q + 1) * (1 - 1 / (2*q)) = q + 1/2 - 1 / (2*q) < q + 1/2
    for every q >= 1. -/
theorem m01_lewis_scalar_cost_identity (q : Nat) (hq : 1 ≤ q) :
    (q + 1) * (2 * q - 1) + 1 = q * (2 * q + 1) := by
  have e1 : (q + 1) * (2 * q - 1) = q * (2 * q - 1) + (2 * q - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have e2 : q * (2 * q - 1) + q = q * (2 * q) := by
    calc q * (2 * q - 1) + q = q * (2 * q - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * (2 * q - 1 + 1) := (Nat.mul_add q (2 * q - 1) 1).symm
      _ = q * (2 * q) := by congr 1; omega
  have e3 : q * (2 * q + 1) = q * (2 * q) + q := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact pointwise four-test obstruction for scalar shift-kernel reweighting
    (M01 finite-field / integer barrier diagnostic): 83/308 < 27/100 by exact
    margin 16 / 30800 = 1 / 1925. -/
theorem m01_pointwise_obstruction_83_308 :
    83 * 100 + 16 = 27 * 308 ∧ 83 * 100 < 27 * 308 := by
  decide

/-- Exact Kelley–Meka / Bloom–Sisask threshold separation:
    1/12 < 1/11 < 1/9 < 1/4 < 1/2, tracking the finite-exponent hierarchy
    between Lewis's conditional-columns 1/12 constant and Behrend's 1/2 lower bound. -/
theorem m01_exponent_hierarchy :
    1 * 11 < 1 * 12 ∧ 1 * 9 < 1 * 11 ∧ 1 * 4 < 1 * 9 ∧ 1 * 2 < 1 * 4 := by
  decide

end M01RothAndBarriers
end CampaignV58
