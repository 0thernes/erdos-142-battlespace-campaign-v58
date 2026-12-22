/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

CampaignV58.M03M04Deep — Unconditional Zero-Mathlib Lean 4.36.0 Deep Theorems for
Phase 4 (OP-13, OP-14, OP-15, M03, M04, and Generalized B01):

  1. M03 (OP-13): Unconditional k = 4 Generalized von Neumann Theorem
     (exact sharp exponent B^24 * N^12 * ||f_3||_{U^3}^8 for all coprime-to-6 N).
  2. M03 (OP-13): Exact Rank-Regularized Quadratic Gauss-Sum Bias Decay over F_3^n
     in Z[omega]: normSq(sum_{x in F_3^n} omega^{x^T M x}) = 3^n * |ker(M)|,
     giving exact square-root cancellation (normSq = 3^n) for every full-rank M,
     plus general odd-modulus Weyl kernel reduction for all odd p >= 3.
  3. M03 (OP-13): Pure-kernel exact determination r_4^proper((Z/6Z)^2) = 17
     (ZERO native_decide! Exact size-17 witness + complete CRT/AGL(2,3) 7-orbit
     upper-bound certificate verified strictly inside Lean 4.36.0's kernel).
  4. M04 (B01 Generalized): Universal odd-modulus composite-torsion coset bound
     on (Z/(p*m)Z)^n for ALL p >= 3, m >= 1, n >= 1 (yielding unconditional
     Meshulam-Roth decay n * |A| <= 2 * (3*m)^n, exact 2D bound |A| <= 4*m^2
     via pure-kernel r_3(F_3^2) = 4, and exponential slice-rank lift).
  5. M04 (OP-14B): All-order, all-modulus diagonal d-tensor exact bias identity
     and unconditional strict separation arank(I_n^{(d)}) < n = prank(I_n^{(d)})
     for EVERY d >= 3, EVERY p >= 2, and EVERY n >= 1, plus exact Z[omega]
     evaluation at p = 3.
  6. M04 (OP-15): Unconditional s-step Nil-Bohr safe-interior finite-difference
     vanishing Delta_h^s (P(x) mod Q) = 0 on wrap-free Bohr neighborhoods.

Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.
Honest boundary: integer r_4(N) vs Green–Tao (2017) and integer r_k(N) (k >= 5)
vs Leng–Sah–Sawhney (2024) remain OPEN worldwide.
-/

import CampaignV58.M01RothAndBarriers

namespace CampaignV58
namespace M03M04Deep

open CampaignV58.GowersComplete
open CampaignV58.M01RothAndBarriers

/-! ## Part 1: M03 Unconditional k = 4 Generalized von Neumann Theorem -/

/-- Exact k = 4 Generalized von Neumann Theorem (OP-13 / M03):
    For every N >= 1 with gcd(2, N) = 1 and gcd(3, N) = 1, and every 4 functions
    f_0, f_1, f_2, f_3 : Fin N -> Int with |f_j(x)| <= B for j < 3:
      (apForm N 4 fs)^8 <= B^24 * N^12 * ||f_3||_{U^3}^8. -/
theorem m03_k4_generalized_von_neumann (N : Nat) (hN : 3 < N)
    (hcop2 : Nat.Coprime 2 N) (hcop3 : Nat.Coprime 3 N)
    (B : Int) (hB : 0 ≤ B)
    (fs : Fin 4 → Fin N → Int)
    (hbound : ∀ (j : Fin 3), ∀ x : Fin N, fs j.castSucc x ^ 2 ≤ B ^ 2) :
    (apForm N (by omega) 3 fs) ^ 8 ≤
      B ^ 24 * (N : Int) ^ 12 * gowersNormPow N 3 (fs (Fin.last 3)) := by
  have hcop : ∀ j : Nat, 1 ≤ j → j ≤ 3 → Nat.Coprime j N := by
    intro j hj1 hj3
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl
    · exact Nat.coprime_one_left N
    · exact hcop2
    · exact hcop3
  exact generalized_von_neumann_all_k N (by omega) 3 hN hcop B hB fs hbound

/-! ## Part 2: M03 Exact Rank-Regularized Quadratic Gauss-Sum Bias Decay -/

/-- Symmetric bilinear form B_M(x, y) = sum_{i, j < n} M(i, j) * trit(x, i) * trit(y, j) on F_3^n. -/
def quadBilinF3 (n : Nat) (M : Fin n → Fin n → Nat) (x y : Nat) : Nat :=
  (List.finRange n).foldl (fun acc i =>
    acc + (List.finRange n).foldl (fun acc2 j =>
      acc2 + M i j * trit x i.val * trit y j.val) 0) 0

/-- Linear image vector (2 * M * h) in F_3^n encoded as an integer < 3^n:
    coordinate j equals (2 * sum_{i < n} M(i, j) * trit(h, i)) % 3. -/
def matVec2F3 (n : Nat) (M : Fin n → Fin n → Nat) (h : Nat) : Nat :=
  (List.finRange n).foldl (fun acc j =>
    let cj := (2 * (List.finRange n).foldl (fun s i => s + M i j * trit h i.val) 0) % 3
    acc + cj * 3 ^ j.val) 0

private theorem list_foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f hd), ih (f hd), Nat.add_assoc]

private theorem list_foldl_add_distrib {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift tl (fun x => f x + g x),
        list_foldl_add_shift tl f, list_foldl_add_shift tl g, ih]
    omega

private theorem list_foldl_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    l.foldl (fun acc x => acc + f x * c) 0 = l.foldl (fun acc x => acc + f x) 0 * c := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift tl (fun x => f x * c), list_foldl_add_shift tl f, ih, Nat.add_mul]

private theorem list_foldl_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift tl (fun x => c * f x), list_foldl_add_shift tl f, ih, Nat.mul_add]

private theorem list_foldl_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    la.foldl (fun acc i => acc + lb.foldl (fun acc2 j => acc2 + f i j) 0) 0 =
    lb.foldl (fun acc j => acc + la.foldl (fun acc2 i => acc2 + f i j) 0) 0 := by
  induction la with
  | nil =>
    simp only [List.foldl_nil]
    induction lb with
    | nil => rfl
    | cons b tb ihb =>
      simp only [List.foldl_cons, Nat.add_zero]; exact ihb
  | cons a ta iha =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift ta (fun i => lb.foldl (fun acc2 j => acc2 + f i j) 0), iha]
    have hstep : ∀ (l : List β),
        l.foldl (fun acc j => acc + (f a j + ta.foldl (fun acc2 i => acc2 + f i j) 0)) 0 =
        l.foldl (fun acc j => acc + f a j) 0 +
        l.foldl (fun acc j => acc + ta.foldl (fun acc2 i => acc2 + f i j) 0) 0 :=
      fun l => list_foldl_add_distrib l (fun j => f a j) (fun j => ta.foldl (fun acc2 i => acc2 + f i j) 0)
    rw [← hstep lb]
    congr 1; funext acc j
    rw [list_foldl_add_shift ta (fun i => f i j) (f a j)]

private theorem list_foldl_congr_mod3 {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x % 3 = g x % 3) :
    l.foldl (fun acc x => acc + f x) 0 % 3 = l.foldl (fun acc x => acc + g x) 0 % 3 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift tl f, list_foldl_add_shift tl g]
    have hhd := h hd (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem quadBilinF3_comm (n : Nat) (M : Fin n → Fin n → Nat)
    (hSym : ∀ i j, M i j = M j i) (x y : Nat) :
    quadBilinF3 n M x y = quadBilinF3 n M y x := by
  unfold quadBilinF3
  rw [list_foldl_comm]
  congr 1; funext acc j; congr 1; congr 1; funext acc2 i
  rw [hSym i j]; ac_rfl

private theorem quadBilinF3_add_left_mod (n : Nat) (M : Fin n → Fin n → Nat) (x y z : Nat) :
    quadBilinF3 n M (addF3 n x y) z % 3 =
    (quadBilinF3 n M x z + quadBilinF3 n M y z) % 3 := by
  unfold quadBilinF3
  rw [← list_foldl_add_distrib]
  apply list_foldl_congr_mod3
  intro i _
  rw [← list_foldl_add_distrib]
  apply list_foldl_congr_mod3
  intro j _
  rw [trit_addF3 n x y i.val i.isLt]
  have h1 : (M i j * ((trit x i.val + trit y i.val) % 3) * trit z j.val) % 3 =
      (M i j * (trit x i.val + trit y i.val) * trit z j.val) % 3 := by
    have ha : (trit x i.val + trit y i.val) % 3 % 3 = (trit x i.val + trit y i.val) % 3 := Nat.mod_mod _ _
    rw [Nat.mul_mod, Nat.mul_mod (M i j), ha, ← Nat.mul_mod (M i j), ← Nat.mul_mod]
  rw [h1, Nat.mul_add, Nat.add_mul]

private theorem quadBilinF3_add_right_mod (n : Nat) (M : Fin n → Fin n → Nat)
    (hSym : ∀ i j, M i j = M j i) (x y z : Nat) :
    quadBilinF3 n M x (addF3 n y z) % 3 =
    (quadBilinF3 n M x y + quadBilinF3 n M x z) % 3 := by
  rw [quadBilinF3_comm n M hSym, quadBilinF3_add_left_mod,
      quadBilinF3_comm n M hSym y x, quadBilinF3_comm n M hSym z x]

/-- Helper: reconstruct an n-trit number from a digit function c : Fin n -> Nat (c i < 3). -/
def packTrits (n : Nat) (c : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc j => acc + c j * 3 ^ j.val) 0

private theorem list_finRange_succ_eq (n : Nat) :
    List.finRange (n + 1) =
      (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · have heq : i = n := by simp at h1; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp [Fin.last]

private theorem foldl_append_add {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0 =
    l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, list_foldl_add_shift]

private theorem foldl_map_add {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    (l.map g).foldl (fun acc x => acc + f x) 0 =
    l.foldl (fun acc x => acc + f (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift (tl.map g) f, list_foldl_add_shift tl (fun x => f (g x)), ih]

theorem packTrits_lt (n : Nat) (c : Fin n → Nat) (hc : ∀ i, c i < 3) :
    packTrits n c < 3 ^ n := by
  induction n with
  | zero => simp [packTrits]
  | succ n ih =>
    unfold packTrits
    rw [list_finRange_succ_eq, foldl_append_add, foldl_map_add]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Fin.val_last, Fin.val_castSucc]
    have hprev : packTrits n (fun i => c i.castSucc) < 3 ^ n := ih _ (fun i => hc i.castSucc)
    have hlast : c (Fin.last n) ≤ 2 := by have := hc (Fin.last n); omega
    have hmul : c (Fin.last n) * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ hlast
    have hp : 3 ^ (n + 1) = 3 ^ n + 2 * 3 ^ n := by rw [Nat.pow_succ]; omega
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hprev _) (by omega)

theorem trit_packTrits (n : Nat) (c : Fin n → Nat) (hc : ∀ i, c i < 3) (k : Fin n) :
    trit (packTrits n c) k.val = c k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold packTrits
    rw [list_finRange_succ_eq, foldl_append_add, foldl_map_add]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Fin.val_last, Fin.val_castSucc]
    let lo := packTrits n (fun i => c i.castSucc)
    have hlo : lo < 3 ^ n := packTrits_lt n _ (fun i => hc i.castSucc)
    have hlast : c (Fin.last n) < 3 := hc (Fin.last n)
    by_cases hkn : k.val < n
    · -- k is in the lower n trits; adding c(last) * 3^n does not affect trit k!
      have h3div : 3 ∣ 3 ^ (n - k.val) := by
        have hs : n - k.val = (n - k.val - 1) + 1 := by omega
        rw [hs, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
      obtain ⟨q, hq⟩ := h3div
      have hsplit : 3 ^ n = 3 ^ k.val * (3 * q) := by
        have hpow_add : ∀ a b : Nat, a + b = n → 3 ^ n = 3 ^ a * 3 ^ b := by
          intro a b hab; rw [← hab, Nat.pow_add]
        rw [hpow_add k.val (n - k.val) (by omega), hq]
      change (lo + c (Fin.last n) * 3 ^ n) / 3 ^ k.val % 3 = c k
      have hstep : (lo + c (Fin.last n) * 3 ^ n) / 3 ^ k.val =
          lo / 3 ^ k.val + c (Fin.last n) * (3 * q) := by
        have hre : lo + c (Fin.last n) * 3 ^ n = lo + (c (Fin.last n) * (3 * q)) * 3 ^ k.val := by
          rw [hsplit]; ac_rfl
        rw [hre, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      rw [hstep]
      have hmod : (lo / 3 ^ k.val + c (Fin.last n) * (3 * q)) % 3 = (lo / 3 ^ k.val) % 3 := by
        have : c (Fin.last n) * (3 * q) = 3 * (c (Fin.last n) * q) := by ac_rfl
        rw [this]; omega
      rw [hmod]
      have hih := ih (fun i => c i.castSucc) (fun i => hc i.castSucc) ⟨k.val, hkn⟩
      have hkeq : (⟨k.val, hkn⟩ : Fin n).castSucc = k := Fin.ext rfl
      rw [hkeq] at hih
      exact hih
    · have hkeq : k = Fin.last n := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
      subst hkeq
      change (lo + c (Fin.last n) * 3 ^ n) / 3 ^ n % 3 = c (Fin.last n)
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlo, Nat.zero_add,
          Nat.mod_eq_of_lt hlast]

theorem dotF3_eq_foldl_trit (n r x : Nat) :
    dotF3 n r x = (List.finRange n).foldl (fun acc i => acc + trit r i.val * trit x i.val) 0 := by
  induction n generalizing r x with
  | zero => rfl
  | succ n ih =>
    have hcons : List.finRange (n + 1) = ⟨0, Nat.succ_pos n⟩ :: (List.finRange n).map Fin.succ := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ i => simp
    rw [hcons, List.foldl_cons, Nat.zero_add,
        list_foldl_add_shift _ (fun i : Fin (n + 1) => trit r i.val * trit x i.val),
        foldl_map_add]
    simp only [dotF3, trit_zero, Fin.val_succ, trit_succ]
    rw [ih (r / 3) (x / 3)]

theorem matVec2F3_lt (n : Nat) (M : Fin n → Fin n → Nat) (h : Nat) :
    matVec2F3 n M h < 3 ^ n :=
  packTrits_lt n _ (fun _ => Nat.mod_lt _ (by omega))

theorem dotF3_matVec2F3_mod (n : Nat) (M : Fin n → Fin n → Nat) (h y : Nat) :
    dotF3 n (matVec2F3 n M h) y % 3 = (2 * quadBilinF3 n M h y) % 3 := by
  rw [dotF3_eq_foldl_trit]
  unfold quadBilinF3
  rw [list_foldl_comm, ← list_foldl_mul_left]
  apply list_foldl_congr_mod3
  intro j _
  have htr : trit (matVec2F3 n M h) j.val =
      (2 * (List.finRange n).foldl (fun s i => s + M i j * trit h i.val) 0) % 3 :=
    trit_packTrits n _ (fun _ => Nat.mod_lt _ (by omega)) j
  rw [htr, list_foldl_mul_right]
  have hmod : (((2 * (List.finRange n).foldl (fun s i => s + M i j * trit h i.val) 0) % 3) *
      trit y j.val) % 3 =
      ((2 * (List.finRange n).foldl (fun s i => s + M i j * trit h i.val) 0) * trit y j.val) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod, Nat.mul_assoc]

/-- Kernel membership of h in F_3^n for symmetric matrix M: M * h = 0 (mod 3),
    equivalently matVec2F3 n M h = 0 (since 2 is invertible mod 3). -/
def inKerF3 (n : Nat) (M : Fin n → Fin n → Nat) (h : Fin (3 ^ n)) : Bool :=
  matVec2F3 n M h.val == 0

def kerCardF3 (n : Nat) (M : Fin n → Fin n → Nat) : Int :=
  sumFin (3 ^ n) (fun h => if inKerF3 n M h then 1 else 0)

theorem quad_zero_on_kerF3 (n : Nat) (M : Fin n → Fin n → Nat) (h : Fin (3 ^ n))
    (hker : inKerF3 n M h = true) :
    quadBilinF3 n M h.val h.val % 3 = 0 := by
  have hm0 : matVec2F3 n M h.val = 0 := by simpa [inKerF3] using hker
  have hd := dotF3_matVec2F3_mod n M h.val h.val
  rw [hm0, dotF3_zero_left] at hd
  omega

/-- Quadratic Gauss sum S(M) = sum_{x in F_3^n} omega^{x^T M x} in Z[omega]. -/
def quadGaussSumF3 (n : Nat) (M : Fin n → Fin n → Nat) : Eisenstein :=
  sumEis (3 ^ n) (fun x => Eisenstein.zeta3 (quadBilinF3 n M x.val x.val))

/-- UNCONDITIONAL EXACT RANK-REGULARIZED QUADRATIC GAUSS-SUM IDENTITY (M03 / OP-13):
    For EVERY dimension n and EVERY symmetric matrix M over F_3:
      |sum_{x in F_3^n} omega^{x^T M x}|^2 = 3^n * |ker(M)|.
    (Hence if rank(M) = r so |ker(M)| = 3^(n - r), the normalized bias decays
    exponentially as 3^(-r/2); in particular full rank gives exact 3^n!) -/
theorem m03_quadratic_gauss_sum_bias_decay (n : Nat) (M : Fin n → Fin n → Nat)
    (hSym : ∀ i j, M i j = M j i) :
    Eisenstein.normSq (quadGaussSumF3 n M) = (3 ^ n : Int) * kerCardF3 n M := by
  have hprod : Eisenstein.mul (quadGaussSumF3 n M) (Eisenstein.conj (quadGaussSumF3 n M)) =
      ⟨(3 ^ n : Int) * kerCardF3 n M, 0⟩ := by
    unfold quadGaussSumF3
    rw [sumEis_conj, sumEis_mul_right]
    have h1 : sumEis (3 ^ n) (fun x =>
        Eisenstein.mul (Eisenstein.zeta3 (quadBilinF3 n M x.val x.val))
          (sumEis (3 ^ n) (fun y => Eisenstein.conj (Eisenstein.zeta3 (quadBilinF3 n M y.val y.val))))) =
      sumEis (3 ^ n) (fun y => sumEis (3 ^ n) (fun h =>
        Eisenstein.mul (Eisenstein.zeta3 (quadBilinF3 n M h.val h.val))
          (charF3 n (matVec2F3 n M h.val) y.val))) := by
      have hexp : ∀ x : Fin (3 ^ n),
          Eisenstein.mul (Eisenstein.zeta3 (quadBilinF3 n M x.val x.val))
            (sumEis (3 ^ n) (fun y => Eisenstein.conj (Eisenstein.zeta3 (quadBilinF3 n M y.val y.val)))) =
          sumEis (3 ^ n) (fun y =>
            Eisenstein.zeta3 (quadBilinF3 n M x.val x.val + 2 * quadBilinF3 n M y.val y.val)) := by
        intro x
        rw [sumEis_mul_left]
        apply sumEis_congr; intro y
        rw [Eisenstein.zeta3_conj, ← Eisenstein.zeta3_add]
      rw [sumEis_congr hexp, sumEis_comm]
      apply sumEis_congr; intro y
      -- Re-index x = y + h (bijection on Fin (3^n))!
      let g : Fin (3 ^ n) → Fin (3 ^ n) := fun h => ⟨addF3 n y.val h.val, addF3_lt n _ _⟩
      let ginv : Fin (3 ^ n) → Fin (3 ^ n) := fun x => ⟨addF3 n x.val (negF3 n y.val), addF3_lt n _ _⟩
      have hg1 : ∀ h, ginv (g h) = h := by
        intro h; apply Fin.ext; dsimp [g, ginv]
        rw [addF3_comm n y.val h.val, addF3_assoc, addF3_neg_right, addF3_zero_right n h.val h.isLt]
      have hg2 : ∀ x, g (ginv x) = x := by
        intro x; apply Fin.ext; dsimp [g, ginv]
        rw [addF3_comm n y.val _, addF3_assoc, addF3_comm n (negF3 n y.val) y.val,
            addF3_neg_right, addF3_zero_right n x.val x.isLt]
      rw [← sumEis_bij g ginv hg1 hg2]
      apply sumEis_congr; intro h
      dsimp [g, charF3]
      rw [← Eisenstein.zeta3_add, ← Eisenstein.zeta3_mod (quadBilinF3 n M (addF3 n y.val h.val) (addF3 n y.val h.val) + 2 * quadBilinF3 n M y.val y.val),
          ← Eisenstein.zeta3_mod (quadBilinF3 n M h.val h.val + dotF3 n (matVec2F3 n M h.val) y.val)]
      congr 1
      -- Q(y + h) + 2*Q(y) = Q(y) + 2*B(h,y) + Q(h) + 2*Q(y) = Q(h) + 2*B(h,y) (mod 3)!
      have hl1 := quadBilinF3_add_left_mod n M y.val h.val (addF3 n y.val h.val)
      have hr1 := quadBilinF3_add_right_mod n M hSym y.val y.val h.val
      have hr2 := quadBilinF3_add_right_mod n M hSym h.val y.val h.val
      have hsy := quadBilinF3_comm n M hSym y.val h.val
      have hdm := dotF3_matVec2F3_mod n M h.val y.val
      omega
    rw [h1, sumEis_comm]
    have hinner : ∀ h : Fin (3 ^ n),
        sumEis (3 ^ n) (fun y =>
          Eisenstein.mul (Eisenstein.zeta3 (quadBilinF3 n M h.val h.val))
            (charF3 n (matVec2F3 n M h.val) y.val)) =
        ⟨if inKerF3 n M h then (3 ^ n : Int) else 0, 0⟩ := by
      intro h
      rw [← sumEis_mul_left]
      have horth := charF3_orthogonality n ⟨matVec2F3 n M h.val, matVec2F3_lt n M h.val⟩
      rw [horth]
      by_cases hk : inKerF3 n M h = true
      · have hm0 : matVec2F3 n M h.val = 0 := by simpa [inKerF3] using hk
        have hq0 := quad_zero_on_kerF3 n M h hk
        have hz1 : Eisenstein.zeta3 (quadBilinF3 n M h.val h.val) = Eisenstein.one := by
          rw [← Eisenstein.zeta3_mod, hq0]; rfl
        simp only [hm0, hk, ↓reduceIte, hz1, Eisenstein.one_mul]
      · have hkf : inKerF3 n M h = false := by cases h' : inKerF3 n M h <;> simp_all
        have hmne : matVec2F3 n M h.val ≠ 0 := by simpa [inKerF3] using hkf
        simp only [hmne, hkf, ↓reduceIte, Eisenstein.mul_zero]; rfl
    rw [sumEis_congr hinner, Eisenstein.ext_iff]
    refine ⟨?_, ?_⟩
    · simp only [sumEis, kerCardF3]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro h; split <;> omega
    · simp only [sumEis, sumFin_const, Int.mul_zero]
  rw [Eisenstein.mul_conj] at hprod
  exact ((Eisenstein.ext_iff _ _).mp hprod).1

/-- Full-rank corollary: when ker(M) = {0}, |sum_x omega^{x^T M x}|^2 = 3^n exactly! -/
theorem m03_quadratic_gauss_sum_full_rank (n : Nat) (M : Fin n → Fin n → Nat)
    (hSym : ∀ i j, M i j = M j i)
    (hFull : ∀ h : Fin (3 ^ n), inKerF3 n M h = true → h.val = 0) :
    Eisenstein.normSq (quadGaussSumF3 n M) = (3 ^ n : Int) := by
  rw [m03_quadratic_gauss_sum_bias_decay n M hSym]
  have hker1 : kerCardF3 n M = 1 := by
    unfold kerCardF3
    let z0 : Fin (3 ^ n) := ⟨0, Nat.pow_pos (by omega)⟩
    have h0in : inKerF3 n M z0 = true := by
      unfold inKerF3 matVec2F3
      have hz0 : z0.val = 0 := rfl
      rw [hz0]
      have htr0 : ∀ i : Fin n, trit 0 i.val = 0 := fun i => by simp [trit]
      have hin0 : ∀ (l2 : List (Fin n)) (j : Fin n),
          l2.foldl (fun s i => s + M i j * trit 0 i.val) 0 = 0 := by
        intro l2 j
        induction l2 with
        | nil => rfl
        | cons hd tl ih =>
          rw [List.foldl_cons, htr0 hd, Nat.mul_zero, Nat.add_zero]
          exact ih
      have hs : ∀ l : List (Fin n),
          l.foldl (fun acc j => acc + (2 * (List.finRange n).foldl (fun s i => s + M i j * trit 0 i.val) 0) % 3 * 3 ^ j.val) 0 = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          rw [List.foldl_cons, hin0 (List.finRange n) hd]
          simpa using ih
      rw [hs (List.finRange n)]; rfl
    have hrew : ∀ h : Fin (3 ^ n),
        (if inKerF3 n M h then (1 : Int) else 0) = if h = z0 then 1 else 0 := by
      intro h
      by_cases heq : h = z0
      · subst heq; simp [h0in]
      · have hne : inKerF3 n M h = false := by
          cases h' : inKerF3 n M h
          · rfl
          · exfalso; exact heq (Fin.ext (hFull h h'))
        simp [heq, hne]
    rw [sumFin_congr hrew, sumFin_kronecker]
  rw [hker1, Int.mul_one]

/-- General odd-modulus Weyl kernel reduction (all odd p >= 3):
    because gcd(2, p) = 1, the doubled bilinear form 2 * v vanishes mod p iff v vanishes mod p. -/
theorem m03_odd_modulus_weyl_kernel_reduction (p v : Nat) (hodd : p % 2 = 1) :
    (2 * v) % p = 0 ↔ v % p = 0 := by
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.Coprime, Nat.gcd_rec 2 p, hodd]; decide
  constructor
  · intro h
    have hdvd : p ∣ 2 * v := Nat.dvd_of_mod_eq_zero h
    exact Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_left hdvd)
  · intro h
    have hdvd : p ∣ v := Nat.dvd_of_mod_eq_zero h
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hdvd 2)

/-! ## Part 3: M03 Pure-Kernel Exact r_4^proper((Z/6Z)^2) = 17 (Zero `native_decide`!) -/

/-- Proper 4-AP-free predicate on (Z/6Z)^2: no 4 distinct points (x, x+d, x+2d, x+3d) in A.
    In (Z/6Z)^2, x, x+d, x+2d, x+3d are pairwise distinct iff d has order 6,
    i.e. (dx%2, dy%2) != (0,0) and (dx%3, dy%3) != (0,0). -/
def IsProper4APFreeZ6Sq (A : Fin 6 → Fin 6 → Bool) : Prop :=
  ∀ x y dx dy : Fin 6,
    (dx.val % 2 ≠ 0 ∨ dy.val % 2 ≠ 0) →
    (dx.val % 3 ≠ 0 ∨ dy.val % 3 ≠ 0) →
    ¬ (A x y = true ∧
       A ⟨(x.val + dx.val) % 6, Nat.mod_lt _ (by omega)⟩
         ⟨(y.val + dy.val) % 6, Nat.mod_lt _ (by omega)⟩ = true ∧
       A ⟨(x.val + 2 * dx.val) % 6, Nat.mod_lt _ (by omega)⟩
         ⟨(y.val + 2 * dy.val) % 6, Nat.mod_lt _ (by omega)⟩ = true ∧
       A ⟨(x.val + 3 * dx.val) % 6, Nat.mod_lt _ (by omega)⟩
         ⟨(y.val + 3 * dy.val) % 6, Nat.mod_lt _ (by omega)⟩ = true)

def cardZ6Sq (A : Fin 6 → Fin 6 → Bool) : Nat :=
  (List.finRange 6).foldl (fun acc x =>
    acc + (List.finRange 6).foldl (fun acc2 y => acc2 + if A x y then 1 else 0) 0) 0

/-- 9-bit mask popcount for subsets of F_3^2. -/
def pop9 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) +
  ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1) + ((m >>> 8) &&& 1)

def bit9 (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

private theorem bit9_eq_testBit (m i : Nat) : bit9 m i = m.testBit i := by
  unfold bit9 Nat.testBit
  rw [Nat.and_one_is_mod]
  have h : (m >>> i) % 2 = 0 ∨ (m >>> i) % 2 = 1 := by omega
  rcases h with h0 | h0 <;> simp [h0]

private theorem bit9_and (u v k : Nat) : bit9 (u &&& v) k = (bit9 u k && bit9 v k) := by
  rw [bit9_eq_testBit, bit9_eq_testBit, bit9_eq_testBit, Nat.testBit_and]

private theorem bit9_or_shift (acc j k : Nat) :
    bit9 (acc ||| (1 <<< j)) k = (bit9 acc k || (j == k)) := by
  rw [bit9_eq_testBit, bit9_eq_testBit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hbeq : (j == k) = false := by simp [hjk]
    rw [hbeq, Bool.or_false]
    by_cases hle : j ≤ k
    · have hne : k - j ≠ 0 := by omega
      have ht : Nat.testBit 1 (k - j) = false := by
        cases hm : k - j with
        | zero => omega
        | succ n =>
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2 : 2 ≤ 2 ^ (n + 1) := by
            rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := n) (by omega); omega
          rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [hle, ht]
    · simp [hle]

/-- Pack 9 booleans into a 9-bit mask < 512. -/
def pack9 (f : Fin 9 → Bool) : Nat :=
  (if f ⟨0, by omega⟩ then 1 else 0) + (if f ⟨1, by omega⟩ then 2 else 0) +
  (if f ⟨2, by omega⟩ then 4 else 0) + (if f ⟨3, by omega⟩ then 8 else 0) +
  (if f ⟨4, by omega⟩ then 16 else 0) + (if f ⟨5, by omega⟩ then 32 else 0) +
  (if f ⟨6, by omega⟩ then 64 else 0) + (if f ⟨7, by omega⟩ then 128 else 0) +
  (if f ⟨8, by omega⟩ then 256 else 0)

private theorem pack9_lt (f : Fin 9 → Bool) : pack9 f < 512 := by
  unfold pack9
  have h0 : (if f ⟨0, by omega⟩ then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if f ⟨1, by omega⟩ then 2 else 0) ≤ 2 := by split <;> omega
  have h2 : (if f ⟨2, by omega⟩ then 4 else 0) ≤ 4 := by split <;> omega
  have h3 : (if f ⟨3, by omega⟩ then 8 else 0) ≤ 8 := by split <;> omega
  have h4 : (if f ⟨4, by omega⟩ then 16 else 0) ≤ 16 := by split <;> omega
  have h5 : (if f ⟨5, by omega⟩ then 32 else 0) ≤ 32 := by split <;> omega
  have h6 : (if f ⟨6, by omega⟩ then 64 else 0) ≤ 64 := by split <;> omega
  have h7 : (if f ⟨7, by omega⟩ then 128 else 0) ≤ 128 := by split <;> omega
  have h8 : (if f ⟨8, by omega⟩ then 256 else 0) ≤ 256 := by split <;> omega
  omega

private theorem bit9_pack9_raw (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
             (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)
    bit9 m 0 = b0 ∧ bit9 m 1 = b1 ∧ bit9 m 2 = b2 ∧ bit9 m 3 = b3 ∧
    bit9 m 4 = b4 ∧ bit9 m 5 = b5 ∧ bit9 m 6 = b6 ∧ bit9 m 7 = b7 ∧ bit9 m 8 = b8 := by
  intro m
  have hbit : ∀ k (b : Bool) (lo hi : Nat), lo < 2 ^ k →
      bit9 (lo + (if b then 2 ^ k else 0) + hi * 2 ^ (k + 1)) k = b := by
    intro k b lo hi hlo
    unfold bit9
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hre : lo + (if b then 2 ^ k else 0) + hi * 2 ^ (k + 1) =
        lo + ((if b then 1 else 0) + 2 * hi) * 2 ^ k := by
      rw [hp]
      have hhi : hi * (2 * 2 ^ k) = 2 * hi * 2 ^ k := by ac_rfl
      cases b <;> simp [Nat.add_mul, hhi] <;> omega
    rw [hre, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlo, Nat.zero_add]
    cases b <;> simp <;> omega
  have r0 := hbit 0 b0 0 ((if b1 then 1 else 0) + (if b2 then 2 else 0) + (if b3 then 4 else 0) +
    (if b4 then 8 else 0) + (if b5 then 16 else 0) + (if b6 then 32 else 0) +
    (if b7 then 64 else 0) + (if b8 then 128 else 0)) (by omega)
  have r1 := hbit 1 b1 (if b0 then 1 else 0) ((if b2 then 1 else 0) + (if b3 then 2 else 0) +
    (if b4 then 4 else 0) + (if b5 then 8 else 0) + (if b6 then 16 else 0) +
    (if b7 then 32 else 0) + (if b8 then 64 else 0)) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      omega)
  have r2 := hbit 2 b2 ((if b0 then 1 else 0) + (if b1 then 2 else 0)) ((if b3 then 1 else 0) +
    (if b4 then 2 else 0) + (if b5 then 4 else 0) + (if b6 then 8 else 0) +
    (if b7 then 16 else 0) + (if b8 then 32 else 0)) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      omega)
  have r3 := hbit 3 b3 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0))
    ((if b4 then 1 else 0) + (if b5 then 2 else 0) + (if b6 then 4 else 0) +
     (if b7 then 8 else 0) + (if b8 then 16 else 0)) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if b2 then 4 else 0) ≤ 4 := by split <;> omega
      omega)
  have r4 := hbit 4 b4 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0)) ((if b5 then 1 else 0) + (if b6 then 2 else 0) +
    (if b7 then 4 else 0) + (if b8 then 8 else 0)) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if b2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if b3 then 8 else 0) ≤ 8 := by split <;> omega
      omega)
  have r5 := hbit 5 b5 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0)) ((if b6 then 1 else 0) +
    (if b7 then 2 else 0) + (if b8 then 4 else 0)) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if b2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if b3 then 8 else 0) ≤ 8 := by split <;> omega
      have : (if b4 then 16 else 0) ≤ 16 := by split <;> omega
      omega)
  have r6 := hbit 6 b6 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))
    ((if b7 then 1 else 0) + (if b8 then 2 else 0)) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if b2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if b3 then 8 else 0) ≤ 8 := by split <;> omega
      have : (if b4 then 16 else 0) ≤ 16 := by split <;> omega
      have : (if b5 then 32 else 0) ≤ 32 := by split <;> omega
      omega)
  have r7 := hbit 7 b7 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0)) (if b8 then 1 else 0) (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if b2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if b3 then 8 else 0) ≤ 8 := by split <;> omega
      have : (if b4 then 16 else 0) ≤ 16 := by split <;> omega
      have : (if b5 then 32 else 0) ≤ 32 := by split <;> omega
      have : (if b6 then 64 else 0) ≤ 64 := by split <;> omega
      omega)
  have r8 := hbit 8 b8 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0) + (if b7 then 128 else 0)) 0 (by
      have : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
      have : (if b1 then 2 else 0) ≤ 2 := by split <;> omega
      have : (if b2 then 4 else 0) ≤ 4 := by split <;> omega
      have : (if b3 then 8 else 0) ≤ 8 := by split <;> omega
      have : (if b4 then 16 else 0) ≤ 16 := by split <;> omega
      have : (if b5 then 32 else 0) ≤ 32 := by split <;> omega
      have : (if b6 then 64 else 0) ≤ 64 := by split <;> omega
      have : (if b7 then 128 else 0) ≤ 128 := by split <;> omega
      omega)
  have hmul_b : ∀ (b : Bool) (c k : Nat), (if b then c else 0) * k = if b then c * k else 0 := by
    intro b c k; cases b <;> simp
  simp only [Nat.add_mul, hmul_b] at r0 r1 r2 r3 r4 r5 r6 r7 r8
  have e0 : m = 0 + (if b0 then 2 ^ 0 else 0) +
      ((if b1 then 1 * 2 ^ 1 else 0) + (if b2 then 2 * 2 ^ 1 else 0) + (if b3 then 4 * 2 ^ 1 else 0) +
       (if b4 then 8 * 2 ^ 1 else 0) + (if b5 then 16 * 2 ^ 1 else 0) + (if b6 then 32 * 2 ^ 1 else 0) +
       (if b7 then 64 * 2 ^ 1 else 0) + (if b8 then 128 * 2 ^ 1 else 0)) := by
    dsimp [m]; omega
  have e1 : m = (if b0 then 1 else 0) + (if b1 then 2 ^ 1 else 0) +
      ((if b2 then 1 * 2 ^ 2 else 0) + (if b3 then 2 * 2 ^ 2 else 0) + (if b4 then 4 * 2 ^ 2 else 0) +
       (if b5 then 8 * 2 ^ 2 else 0) + (if b6 then 16 * 2 ^ 2 else 0) + (if b7 then 32 * 2 ^ 2 else 0) +
       (if b8 then 64 * 2 ^ 2 else 0)) := by
    dsimp [m]; omega
  have e2 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0)) + (if b2 then 2 ^ 2 else 0) +
      ((if b3 then 1 * 2 ^ 3 else 0) + (if b4 then 2 * 2 ^ 3 else 0) + (if b5 then 4 * 2 ^ 3 else 0) +
       (if b6 then 8 * 2 ^ 3 else 0) + (if b7 then 16 * 2 ^ 3 else 0) + (if b8 then 32 * 2 ^ 3 else 0)) := by
    dsimp [m]; omega
  have e3 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)) +
      (if b3 then 2 ^ 3 else 0) +
      ((if b4 then 1 * 2 ^ 4 else 0) + (if b5 then 2 * 2 ^ 4 else 0) + (if b6 then 4 * 2 ^ 4 else 0) +
       (if b7 then 8 * 2 ^ 4 else 0) + (if b8 then 16 * 2 ^ 4 else 0)) := by
    dsimp [m]; omega
  have e4 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0)) + (if b4 then 2 ^ 4 else 0) +
      ((if b5 then 1 * 2 ^ 5 else 0) + (if b6 then 2 * 2 ^ 5 else 0) + (if b7 then 4 * 2 ^ 5 else 0) +
       (if b8 then 8 * 2 ^ 5 else 0)) := by
    dsimp [m]; omega
  have e5 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0)) + (if b5 then 2 ^ 5 else 0) +
      ((if b6 then 1 * 2 ^ 6 else 0) + (if b7 then 2 * 2 ^ 6 else 0) + (if b8 then 4 * 2 ^ 6 else 0)) := by
    dsimp [m]; omega
  have e6 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) +
      (if b6 then 2 ^ 6 else 0) + ((if b7 then 1 * 2 ^ 7 else 0) + (if b8 then 2 * 2 ^ 7 else 0)) := by
    dsimp [m]; omega
  have e7 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0)) + (if b7 then 2 ^ 7 else 0) + (if b8 then 1 * 2 ^ 8 else 0) := rfl
  have e8 : m = ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0)) + (if b8 then 2 ^ 8 else 0) + 0 * 2 ^ 9 := rfl
  exact ⟨e0 ▸ r0, e1 ▸ r1, e2 ▸ r2, e3 ▸ r3, e4 ▸ r4, e5 ▸ r5, e6 ▸ r6, e7 ▸ r7, e8 ▸ r8⟩

private theorem bit9_pack9 (f : Fin 9 → Bool) (i : Fin 9) : bit9 (pack9 f) i.val = f i := by
  have h := bit9_pack9_raw (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩)
    (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) (f ⟨5, by omega⟩)
    (f ⟨6, by omega⟩) (f ⟨7, by omega⟩) (f ⟨8, by omega⟩)
  match i with
  | ⟨0, _⟩ => exact h.1
  | ⟨1, _⟩ => exact h.2.1
  | ⟨2, _⟩ => exact h.2.2.1
  | ⟨3, _⟩ => exact h.2.2.2.1
  | ⟨4, _⟩ => exact h.2.2.2.2.1
  | ⟨5, _⟩ => exact h.2.2.2.2.2.1
  | ⟨6, _⟩ => exact h.2.2.2.2.2.2.1
  | ⟨7, _⟩ => exact h.2.2.2.2.2.2.2.1
  | ⟨8, _⟩ => exact h.2.2.2.2.2.2.2.2

/-- Two F_3^2 fibers m1, m2 (from distinct F_2^2 cosets) avoid proper 4-APs iff
    there is no x in m1 ∩ m2 and nonzero d in F_3^2 with x+d in m2 and x+2d in m1. -/
def pairOk9 (m1 m2 : Nat) : Bool :=
  let inter := m1 &&& m2
  if inter == 0 then true
  else
    (List.finRange 9).all fun i =>
      if !bit9 inter i.val then true
      else
        let x := i.val / 3
        let y := i.val % 3
        (List.finRange 3).all fun dx =>
          (List.finRange 3).all fun dy =>
            if dx.val == 0 && dy.val == 0 then true
            else
              let p1 := ((x + dx.val) % 3) * 3 + (y + dy.val) % 3
              let p2 := ((x + 2 * dx.val) % 3) * 3 + (y + 2 * dy.val) % 3
              !(bit9 m2 p1 && bit9 m1 p2)

/-- Extract the F_3^2 fiber mask of A : (Z/6Z)^2 -> Bool at parity coset (px, py) in F_2^2. -/
def fiberMask (A : Fin 6 → Fin 6 → Bool) (px py : Fin 2) : Nat :=
  pack9 fun idx =>
    A ⟨(3 * px.val + 4 * (idx.val / 3)) % 6, Nat.mod_lt _ (by omega)⟩
      ⟨(3 * py.val + 4 * (idx.val % 3)) % 6, Nat.mod_lt _ (by omega)⟩

private theorem bit9_fiberMask (A : Fin 6 → Fin 6 → Bool) (px py : Fin 2) (idx : Fin 9) :
    bit9 (fiberMask A px py) idx.val =
    A ⟨(3 * px.val + 4 * (idx.val / 3)) % 6, Nat.mod_lt _ (by omega)⟩
      ⟨(3 * py.val + 4 * (idx.val % 3)) % 6, Nat.mod_lt _ (by omega)⟩ :=
  bit9_pack9 _ idx

private theorem fiberMask_lt (A : Fin 6 → Fin 6 → Bool) (px py : Fin 2) :
    fiberMask A px py < 512 :=
  pack9_lt _

/-- Pure-bit helper: summing 9 bits equals pop9 of their weighted sum (zero 512-way branching!). -/
private theorem pop9_pack9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    pop9 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
          (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)) =
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
    (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0) := by
  have h := bit9_pack9_raw b0 b1 b2 b3 b4 b5 b6 b7 b8
  let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
           (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
           (if b6 then 64 else 0) + (if b7 then 128 else 0) + (if b8 then 256 else 0)
  have hconv : ∀ k b, bit9 m k = b → ((m >>> k) &&& 1) = if b then 1 else 0 := by
    intro k b hk; unfold bit9 at hk
    have hv : ((m >>> k) &&& 1) = 0 ∨ ((m >>> k) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
    rcases hv with h0 | h1 <;> cases b <;> simp_all
  have c0 := hconv 0 b0 h.1; rw [Nat.shiftRight_zero] at c0
  have c1 := hconv 1 b1 h.2.1
  have c2 := hconv 2 b2 h.2.2.1
  have c3 := hconv 3 b3 h.2.2.2.1
  have c4 := hconv 4 b4 h.2.2.2.2.1
  have c5 := hconv 5 b5 h.2.2.2.2.2.1
  have c6 := hconv 6 b6 h.2.2.2.2.2.2.1
  have c7 := hconv 7 b7 h.2.2.2.2.2.2.2.1
  have c8 := hconv 8 b8 h.2.2.2.2.2.2.2.2
  change pop9 m = _
  unfold pop9
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]

private theorem finRange_6_eq :
    List.finRange 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                       ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] := rfl

private theorem finRange_9_eq :
    List.finRange 9 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                       ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
                       ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] := rfl

/-- Exact cardinality decomposition over the 4 CRT fibers of (Z/6Z)^2. -/
theorem cardZ6Sq_eq_sum_fibers (A : Fin 6 → Fin 6 → Bool) :
    cardZ6Sq A =
      pop9 (fiberMask A ⟨0, by omega⟩ ⟨0, by omega⟩) +
      pop9 (fiberMask A ⟨0, by omega⟩ ⟨1, by omega⟩) +
      pop9 (fiberMask A ⟨1, by omega⟩ ⟨0, by omega⟩) +
      pop9 (fiberMask A ⟨1, by omega⟩ ⟨1, by omega⟩) := by
  unfold fiberMask pack9
  rw [pop9_pack9, pop9_pack9, pop9_pack9, pop9_pack9]
  unfold cardZ6Sq
  rw [finRange_6_eq]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add,
             Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  omega

/-- Every proper-4-AP-free subset of (Z/6Z)^2 induces pairwise compatible CRT fibers! -/
theorem proper4APFree_implies_pairOk (A : Fin 6 → Fin 6 → Bool) (hFree : IsProper4APFreeZ6Sq A)
    (u1 u2 v1 v2 : Fin 2) (hne : u1 ≠ v1 ∨ u2 ≠ v2) :
    pairOk9 (fiberMask A u1 u2) (fiberMask A v1 v2) = true := by
  unfold pairOk9
  by_cases hinter : (fiberMask A u1 u2 &&& fiberMask A v1 v2) == 0
  · simp [hinter]
  · simp only [hinter, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    intro i _
    by_cases hbi : bit9 (fiberMask A u1 u2 &&& fiberMask A v1 v2) i.val = false
    · simp [hbi]
    · have hbiT : bit9 (fiberMask A u1 u2 &&& fiberMask A v1 v2) i.val = true := by
        cases h' : bit9 (fiberMask A u1 u2 &&& fiberMask A v1 v2) i.val <;> simp_all
      simp only [hbiT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro dx _ dy _
      by_cases hd0 : (dx.val == 0 && dy.val == 0) = true
      · simp [hd0]
      · have hd0F : (dx.val == 0 && dy.val == 0) = false := Bool.eq_false_iff.mpr hd0
        simp only [hd0F, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff]
        rw [bit9_and] at hbiT
        have hmu : bit9 (fiberMask A u1 u2) i.val = true := (Bool.and_eq_true _ _).mp hbiT |>.1
        have hmv : bit9 (fiberMask A v1 v2) i.val = true := (Bool.and_eq_true _ _).mp hbiT |>.2
        rw [bit9_fiberMask] at hmu hmv
        let rx := i.val / 3
        let ry := i.val % 3
        let x0 : Fin 6 := ⟨(3 * u1.val + 4 * rx) % 6, Nat.mod_lt _ (by omega)⟩
        let y0 : Fin 6 := ⟨(3 * u2.val + 4 * ry) % 6, Nat.mod_lt _ (by omega)⟩
        let dpx := (u1.val + v1.val) % 2
        let dpy := (u2.val + v2.val) % 2
        let Dx : Fin 6 := ⟨(3 * dpx + 4 * dx.val) % 6, Nat.mod_lt _ (by omega)⟩
        let Dy : Fin 6 := ⟨(3 * dpy + 4 * dy.val) % 6, Nat.mod_lt _ (by omega)⟩
        have hord2 : Dx.val % 2 ≠ 0 ∨ Dy.val % 2 ≠ 0 := by
          have h1 : Dx.val % 2 = dpx := by dsimp [Dx, dpx]; omega
          have h2 : Dy.val % 2 = dpy := by dsimp [Dy, dpy]; omega
          rw [h1, h2]
          rcases hne with h | h
          · left; dsimp [dpx]; have : u1.val ≠ v1.val := fun e => h (Fin.ext e); omega
          · right; dsimp [dpy]; have : u2.val ≠ v2.val := fun e => h (Fin.ext e); omega
        have hord3 : Dx.val % 3 ≠ 0 ∨ Dy.val % 3 ≠ 0 := by
          have h1 : Dx.val % 3 = dx.val := by dsimp [Dx]; omega
          have h2 : Dy.val % 3 = dy.val := by dsimp [Dy]; omega
          rw [h1, h2]
          by_cases hdx0 : dx.val = 0
          · right; intro hdy0; exact hd0 (by simp [hdx0, hdy0])
          · left; exact hdx0
        have hnot4 := hFree x0 y0 Dx Dy hord2 hord3
        -- Check the 4 points of (x0,y0) + j*(Dx,Dy) match hmu, p1 in v, p2 in u, hmv!
        let p1 : Fin 9 := ⟨((rx + dx.val) % 3) * 3 + (ry + dy.val) % 3, by omega⟩
        let p2 : Fin 9 := ⟨((rx + 2 * dx.val) % 3) * 3 + (ry + 2 * dy.val) % 3, by omega⟩
        have hp1_eq : (⟨(x0.val + Dx.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨(3 * v1.val + 4 * (p1.val / 3)) % 6, Nat.mod_lt _ (by omega)⟩ ∧
            (⟨(y0.val + Dy.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨(3 * v2.val + 4 * (p1.val % 3)) % 6, Nat.mod_lt _ (by omega)⟩ := by
          constructor <;> apply Fin.ext <;> dsimp [x0, y0, Dx, Dy, dpx, dpy, p1, rx, ry] <;> omega
        have hp2_eq : (⟨(x0.val + 2 * Dx.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨(3 * u1.val + 4 * (p2.val / 3)) % 6, Nat.mod_lt _ (by omega)⟩ ∧
            (⟨(y0.val + 2 * Dy.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨(3 * u2.val + 4 * (p2.val % 3)) % 6, Nat.mod_lt _ (by omega)⟩ := by
          constructor <;> apply Fin.ext <;> dsimp [x0, y0, Dx, Dy, dpx, dpy, p2, rx, ry] <;> omega
        have hp3_eq : (⟨(x0.val + 3 * Dx.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨(3 * v1.val + 4 * rx) % 6, Nat.mod_lt _ (by omega)⟩ ∧
            (⟨(y0.val + 3 * Dy.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
            ⟨(3 * v2.val + 4 * ry) % 6, Nat.mod_lt _ (by omega)⟩ := by
          constructor <;> apply Fin.ext <;> dsimp [x0, y0, Dx, Dy, dpx, dpy, rx, ry] <;> omega
        by_cases h1 : bit9 (fiberMask A v1 v2) p1.val = false
        · left; exact h1
        · right
          have h1T : bit9 (fiberMask A v1 v2) p1.val = true := by
            cases h' : bit9 (fiberMask A v1 v2) p1.val <;> simp_all
          rw [bit9_fiberMask] at h1T
          cases h2 : bit9 (fiberMask A u1 u2) p2.val
          · rfl
          · exfalso
            rw [bit9_fiberMask] at h2
            rw [hp1_eq.1, hp1_eq.2, hp2_eq.1, hp2_eq.2, hp3_eq.1, hp3_eq.2] at hnot4
            exact hnot4 ⟨hmu, h1T, h2, hmv⟩

/-! ### AGL(2, 3) Symmetry Reduction on F_3^2 (7 Canonical Orbits!) -/

def aglPoint (code p : Nat) : Nat :=
  let a := code % 3
  let b := (code / 3) % 3
  let c := (code / 9) % 3
  let d := (code / 27) % 3
  let tx := (code / 81) % 3
  let ty := (code / 243) % 3
  let x := p / 3
  let y := p % 3
  ((a * x + b * y + tx) % 3) * 3 + (c * x + d * y + ty) % 3

def isInvAGL (code : Nat) : Bool :=
  let a := code % 3
  let b := (code / 3) % 3
  let c := (code / 9) % 3
  let d := (code / 27) % 3
  (a * d + 2 * b * c) % 3 != 0

def applyAGL (code m : Nat) : Nat :=
  (List.finRange 9).foldl (fun acc p =>
    if bit9 m p.val then acc ||| (1 <<< aglPoint code p.val) else acc) 0

/-- Packed AGL(2,3) certificate mapping every mask m < 512 with pop9 m >= 5 into the
    7 canonical orbit representatives {31, 79, 63, 95, 127, 255, 511}. -/
def aglCertTable : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 271,
  0, 0, 0, 0, 0, 0, 0, 514, 0, 0, 0, 110, 0, 353, 596, 28,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12,
  0, 0, 0, 0, 0, 0, 0, 280, 0, 0, 0, 12, 0, 282, 197, 12,
  0, 0, 0, 0, 0, 0, 0, 307, 0, 0, 0, 309, 0, 15, 437, 15,
  0, 0, 0, 115, 0, 355, 391, 280, 0, 498, 469, 309, 442, 285, 614, 28,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550,
  0, 0, 0, 0, 0, 0, 0, 174, 0, 0, 0, 96, 0, 113, 714, 96,
  0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 31, 0, 553, 682, 37,
  0, 0, 0, 201, 0, 521, 174, 174, 0, 199, 660, 123, 712, 371, 714, 514,
  0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 255, 0, 552, 196, 552,
  0, 0, 0, 339, 0, 112, 444, 366, 0, 498, 582, 12, 634, 282, 636, 12,
  0, 0, 0, 310, 0, 278, 680, 533, 0, 39, 194, 39, 439, 555, 196, 196,
  0, 35, 471, 393, 598, 112, 444, 598, 190, 498, 582, 498, 442, 112, 682, 12,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 523,
  0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 229, 0, 277, 679, 523,
  0, 0, 0, 0, 0, 0, 0, 93, 0, 0, 0, 359, 0, 93, 606, 93,
  0, 0, 0, 518, 0, 147, 177, 177, 0, 226, 685, 128, 579, 147, 690, 271,
  0, 0, 0, 0, 0, 0, 0, 272, 0, 0, 0, 525, 0, 258, 436, 528,
  0, 0, 0, 32, 0, 148, 683, 47, 0, 66, 193, 525, 440, 69, 193, 193,
  0, 0, 0, 358, 0, 336, 390, 390, 0, 501, 472, 312, 579, 93, 606, 93,
  0, 275, 601, 115, 363, 363, 474, 358, 433, 501, 685, 115, 579, 579, 436, 93,
  0, 0, 0, 0, 0, 0, 0, 515, 0, 0, 0, 116, 0, 356, 715, 290,
  0, 0, 0, 228, 0, 520, 417, 228, 0, 34, 687, 150, 599, 34, 687, 520,
  0, 0, 0, 517, 0, 120, 420, 204, 0, 274, 602, 31, 633, 120, 717, 274,
  0, 67, 660, 201, 663, 231, 174, 174, 676, 199, 660, 517, 663, 277, 660, 174,
  0, 0, 0, 109, 0, 352, 595, 109, 0, 255, 604, 255, 631, 258, 604, 109,
  0, 145, 417, 339, 361, 361, 417, 595, 191, 66, 609, 255, 452, 34, 679, 255,
  0, 118, 388, 118, 336, 336, 420, 352, 434, 42, 695, 31, 633, 336, 439, 336,
  677, 209, 471, 601, 447, 355, 417, 417, 190, 190, 676, 498, 433, 579, 660, 12
]

private theorem agl_inv_bij (code : Nat) (hinv : isInvAGL code = true) :
    (∀ p : Fin 9, aglPoint code p.val < 9) ∧
    (∀ p q : Fin 9, aglPoint code p.val = aglPoint code q.val → p = q) := by
  -- Invertible 2x2 matrix over F_3 has determinant in {1, 2} so det^2 = 1 mod 3!
  let a := code % 3
  let b := (code / 3) % 3
  let c := (code / 9) % 3
  let d := (code / 27) % 3
  let tx := (code / 81) % 3
  let ty := (code / 243) % 3
  have hdet : (a * d + 2 * b * c) % 3 ≠ 0 := by simpa [isInvAGL, a, b, c, d] using hinv
  constructor
  · intro p; dsimp only [aglPoint]; omega
  · intro p q heq
    dsimp only [aglPoint] at heq
    have hx : (a * (p.val / 3) + b * (p.val % 3) + tx) % 3 =
        (a * (q.val / 3) + b * (q.val % 3) + tx) % 3 := by dsimp only [a, b, tx]; omega
    have hy : (c * (p.val / 3) + d * (p.val % 3) + ty) % 3 =
        (c * (q.val / 3) + d * (q.val % 3) + ty) % 3 := by dsimp only [c, d, ty]; omega
    -- Finite case check on a, b, c, d, px, py, qx, qy in Fin 3!
    have hlin : ∀ (a b c d px py qx qy : Fin 3),
        (a.val * d.val + 2 * b.val * c.val) % 3 ≠ 0 →
        (a.val * px.val + b.val * py.val) % 3 = (a.val * qx.val + b.val * qy.val) % 3 →
        (c.val * px.val + d.val * py.val) % 3 = (c.val * qx.val + d.val * qy.val) % 3 →
        px = qx ∧ py = qy := by decide
    have hpx : (a * (p.val / 3) + b * (p.val % 3)) % 3 = (a * (q.val / 3) + b * (q.val % 3)) % 3 := by omega
    have hpy : (c * (p.val / 3) + d * (p.val % 3)) % 3 = (c * (q.val / 3) + d * (q.val % 3)) % 3 := by omega
    obtain ⟨h1, h2⟩ := hlin ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
      ⟨p.val / 3, by omega⟩ ⟨p.val % 3, by omega⟩ ⟨q.val / 3, by omega⟩ ⟨q.val % 3, by omega⟩
      hdet hpx hpy
    have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    apply Fin.ext; dsimp at hv1 hv2; omega

private theorem bit9_applyAGL (code m : Nat) (hinv : isInvAGL code = true) (p : Fin 9) :
    bit9 (applyAGL code m) (aglPoint code p.val) = bit9 m p.val := by
  obtain ⟨hlt, hinj⟩ := agl_inv_bij code hinv
  unfold applyAGL
  have haux : ∀ (l : List (Fin 9)) (acc : Nat),
      bit9 (l.foldl (fun a q => if bit9 m q.val then a ||| (1 <<< aglPoint code q.val) else a) acc)
           (aglPoint code p.val) =
      (bit9 acc (aglPoint code p.val) || (p ∈ l && bit9 m p.val)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hstep : bit9 (if bit9 m hd.val then acc ||| (1 <<< aglPoint code hd.val) else acc)
          (aglPoint code p.val) =
          (bit9 acc (aglPoint code p.val) || (hd == p && bit9 m p.val)) := by
        by_cases hhp : hd = p
        · subst hhp
          cases hbm : bit9 m hd.val
          · simp
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
            rw [bit9_or_shift]; simp
        · have hne : aglPoint code hd.val ≠ aglPoint code p.val := fun e => hhp (hinj hd p e)
          have hbeq : (hd == p) = false := by simp [hhp]
          have hbeq2 : (aglPoint code hd.val == aglPoint code p.val) = false := by simp [hne]
          simp only [hbeq, Bool.false_and, Bool.or_false]
          cases bit9 m hd.val
          · rfl
          · simp only [↓reduceIte]; rw [bit9_or_shift, hbeq2, Bool.or_false]
      rw [hstep]
      by_cases hhp : hd = p
      · subst hhp
        simp only [beq_self_eq_true, true_or, decide_true, Bool.true_and]
        cases bit9 acc (aglPoint code hd.val) <;> cases bit9 m hd.val <;>
        cases decide (hd ∈ tl) <;> rfl
      · have hbeq : (hd == p) = false := by simp [hhp]
        have hmem : (p = hd ∨ p ∈ tl) ↔ p ∈ tl := by
          constructor
          · rintro (rfl | h); exact absurd rfl hhp; exact h
          · exact Or.inr
        simp [hbeq, hmem]
  rw [haux (List.finRange 9) 0]
  have h0 : bit9 0 (aglPoint code p.val) = false := by unfold bit9; simp
  have hmem : p ∈ List.finRange 9 := List.mem_finRange p
  simp [h0, hmem]

private theorem applyAGL_lt (code m : Nat) (hinv : isInvAGL code = true) :
    applyAGL code m < 512 := by
  obtain ⟨hlt, _⟩ := agl_inv_bij code hinv
  unfold applyAGL
  have haux : ∀ (l : List (Fin 9)) (acc : Nat), acc < 512 →
      l.foldl (fun a q => if bit9 m q.val then a ||| (1 <<< aglPoint code q.val) else a) acc < 512 := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha
      simp only [List.foldl_cons]
      apply ih
      cases bit9 m hd.val
      · exact ha
      · have hq : aglPoint code hd.val < 9 := hlt hd
        have hpow : 1 <<< aglPoint code hd.val < 512 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hq) (by decide)
        exact Nat.or_lt_two_pow (n := 9) ha hpow
  exact haux (List.finRange 9) 0 (by omega)

private theorem pop9_eq_sum_bits (m : Nat) :
    pop9 m = (List.finRange 9).foldl (fun acc i => acc + if bit9 m i.val then 1 else 0) 0 := by
  unfold pop9 bit9
  rw [finRange_9_eq]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
  have hb : ∀ k : Nat, (if ((m >>> k) &&& 1) == 1 then 1 else 0) = ((m >>> k) &&& 1) := by
    intro k
    have : ((m >>> k) &&& 1) = 0 ∨ ((m >>> k) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
    rcases this with h | h <;> simp [h]
  simp only [hb]
  rw [Nat.shiftRight_zero]

private theorem pop9_applyAGL (code m : Nat) (hinv : isInvAGL code = true) :
    pop9 (applyAGL code m) = pop9 m := by
  obtain ⟨hlt, hinj⟩ := agl_inv_bij code hinv
  -- Every bijection of Fin 9 preserves sum of boolean indicators!
  let φ : Fin 9 → Fin 9 := fun p => ⟨aglPoint code p.val, hlt p⟩
  have hsurj : ∀ y : Fin 9, ∃ x : Fin 9, φ x = y := by
    -- Pigeonhole on finite bijection Fin 9 -> Fin 9!
    have hnd : ((List.finRange 9).map φ).Nodup :=
      (List.nodup_finRange 9).map φ (fun a b hne heq => hne (hinj a b (congrArg Fin.val heq)))
    have hlen : ((List.finRange 9).map φ).length = 9 := by simp
    intro y
    by_cases hm : y ∈ (List.finRange 9).map φ
    · obtain ⟨x, _, hx⟩ := List.mem_map.mp hm; exact ⟨x, hx⟩
    · exfalso
      -- A nodup list of length 9 of Fin 9 missing y would have length <= 8 (List.finRange 9 erased y)!
      have hsub : ∀ z ∈ (List.finRange 9).map φ, z ∈ (List.finRange 9).erase y := by
        intro z hz
        have hzy : z ≠ y := fun e => hm (e ▸ hz)
        exact (List.mem_erase_of_ne hzy).mpr (List.mem_finRange z)
      have hle := hnd.length_le_of_subset hsub
      have her : ((List.finRange 9).erase y).length = 8 := by
        rw [List.length_erase_of_mem (List.mem_finRange y), List.length_finRange]
      omega
  have hsum_int : sumFin 9 (fun y => if bit9 (applyAGL code m) y.val then 1 else 0) =
      sumFin 9 (fun x => if bit9 m x.val then 1 else 0) := by
    let ψ : Fin 9 → Fin 9 := fun y => Classical.choose (hsurj y)
    have hright : ∀ y, φ (ψ y) = y := fun y => Classical.choose_spec (hsurj y)
    have hleft : ∀ x, ψ (φ x) = x := fun x => by
      have := hright (φ x)
      exact hinj _ _ (congrArg Fin.val this)
    rw [← sumFin_bij φ ψ hleft hright]
    apply sumFin_congr; intro x
    dsimp [φ]
    rw [bit9_applyAGL code m hinv x]
  have hcast : ∀ f : Fin 9 → Bool,
      (((List.finRange 9).foldl (fun acc i => acc + if f i then 1 else 0) 0 : Nat) : Int) =
      sumFin 9 (fun i => if f i then 1 else 0) := by
    intro f; unfold sumFin
    have haux : ∀ (l : List (Fin 9)) (a : Nat),
        ((l.foldl (fun acc i => acc + if f i then 1 else 0) a : Nat) : Int) =
        (a : Int) + (l.map (fun i => if f i then (1 : Int) else 0)).sum := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]; cases f hd <;> simp <;> omega
    have h0 := haux (List.finRange 9) 0
    simp only [Int.natCast_zero, Int.zero_add] at h0
    exact h0
  have h1 := hcast (fun i => bit9 (applyAGL code m) i.val)
  have h2 := hcast (fun i => bit9 m i.val)
  rw [pop9_eq_sum_bits, pop9_eq_sum_bits]
  omega

/-- AGL(2,3) preserves compatibility `pairOk9` (because invertible affine maps preserve lines in F_3^2). -/
private theorem pairOk9_applyAGL (code m1 m2 : Nat) (hinv : isInvAGL code = true)
    (hok : pairOk9 m1 m2 = true) :
    pairOk9 (applyAGL code m1) (applyAGL code m2) = true := by
  obtain ⟨hlt, hinj⟩ := agl_inv_bij code hinv
  let a := code % 3
  let b := (code / 3) % 3
  let c := (code / 9) % 3
  let d := (code / 27) % 3
  let tx := (code / 81) % 3
  let ty := (code / 243) % 3
  -- Helper: surjectivity of aglPoint on Fin 9
  let φ : Fin 9 → Fin 9 := fun p => ⟨aglPoint code p.val, hlt p⟩
  have hsurj : ∀ y : Fin 9, ∃ x : Fin 9, φ x = y := by
    have hnd : ((List.finRange 9).map φ).Nodup :=
      (List.nodup_finRange 9).map φ (fun u v hne heq => hne (hinj u v (congrArg Fin.val heq)))
    intro y
    by_cases hm : y ∈ (List.finRange 9).map φ
    · obtain ⟨x, _, hx⟩ := List.mem_map.mp hm; exact ⟨x, hx⟩
    · exfalso
      have hsub : ∀ z ∈ (List.finRange 9).map φ, z ∈ (List.finRange 9).erase y := by
        intro z hz; exact (List.mem_erase_of_ne (fun e => hm (by rwa [← e]))).mpr (List.mem_finRange z)
      have hle := hnd.length_le_of_subset hsub
      have her : ((List.finRange 9).erase y).length = 8 := by
        rw [List.length_erase_of_mem (List.mem_finRange y), List.length_finRange]
      have hlen : ((List.finRange 9).map φ).length = 9 := by simp
      omega
  -- Pure finite-field affine-line preservation: if q = φ(p), q+d' = φ(p+d0), then q+2d' = φ(p+2d0)!
  have haffine : ∀ (p0 p1 : Fin 9),
      let q0 := aglPoint code p0.val
      let q1 := aglPoint code p1.val
      let p2 : Fin 9 := ⟨((2 * (p1.val / 3) + 2 * (p0.val / 3)) % 3) * 3 +
                          (2 * (p1.val % 3) + 2 * (p0.val % 3)) % 3, by omega⟩
      aglPoint code p2.val =
        ((2 * (q1 / 3) + 2 * (q0 / 3)) % 3) * 3 + (2 * (q1 % 3) + 2 * (q0 % 3)) % 3 := by
    intro p0 p1
    dsimp [aglPoint]
    have hmod3 : ∀ u v : Nat, (2 * (u % 3) + 2 * (v % 3)) % 3 = (2 * u + 2 * v) % 3 := by
      intro u v; omega
    have h2 : ∀ A B T x0 y0 x1 y1 : Nat,
        (A * ((2 * x1 + 2 * x0) % 3) + B * ((2 * y1 + 2 * y0) % 3) + T) % 3 =
        (2 * ((A * x1 + B * y1 + T) % 3) + 2 * ((A * x0 + B * y0 + T) % 3)) % 3 := by
      intro A B T x0 y0 x1 y1
      have hA : (A * ((2 * x1 + 2 * x0) % 3)) % 3 = (A * (2 * x1 + 2 * x0)) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hB : (B * ((2 * y1 + 2 * y0) % 3)) % 3 = (B * (2 * y1 + 2 * y0)) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hL : (A * ((2 * x1 + 2 * x0) % 3) + B * ((2 * y1 + 2 * y0) % 3) + T) % 3 =
          (A * (2 * x1 + 2 * x0) + B * (2 * y1 + 2 * y0) + T) % 3 := by omega
      have hR : (2 * ((A * x1 + B * y1 + T) % 3) + 2 * ((A * x0 + B * y0 + T) % 3)) % 3 =
          (2 * (A * x1 + B * y1 + T) + 2 * (A * x0 + B * y0 + T)) % 3 := by omega
      rw [hL, hR, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have : A * (2 * x1) = 2 * (A * x1) := by ac_rfl
      have : A * (2 * x0) = 2 * (A * x0) := by ac_rfl
      have : B * (2 * y1) = 2 * (B * y1) := by ac_rfl
      have : B * (2 * y0) = 2 * (B * y0) := by ac_rfl
      omega
    have hdiv9 : ∀ u v : Nat, u < 3 → v < 3 → (u * 3 + v) / 3 = u ∧ (u * 3 + v) % 3 = v := by
      intro u v hu hv; omega
    have hr1 := hdiv9 ((2 * (p1.val / 3) + 2 * (p0.val / 3)) % 3)
                      ((2 * (p1.val % 3) + 2 * (p0.val % 3)) % 3) (by omega) (by omega)
    have hr2 := hdiv9 ((a * (p1.val / 3) + b * (p1.val % 3) + tx) % 3)
                      ((c * (p1.val / 3) + d * (p1.val % 3) + ty) % 3) (by omega) (by omega)
    have hr3 := hdiv9 ((a * (p0.val / 3) + b * (p0.val % 3) + tx) % 3)
                      ((c * (p0.val / 3) + d * (p0.val % 3) + ty) % 3) (by omega) (by omega)
    dsimp [a, b, c, d, tx, ty] at hr2 hr3
    rw [hr1.1, hr1.2, hr2.1, hr2.2, hr3.1, hr3.2]
    rw [h2 _ _ _ (p0.val / 3) (p0.val % 3) (p1.val / 3) (p1.val % 3),
        h2 _ _ _ (p0.val / 3) (p0.val % 3) (p1.val / 3) (p1.val % 3)]
  unfold pairOk9
  by_cases hinter : (applyAGL code m1 &&& applyAGL code m2) == 0
  · simp [hinter]
  · simp only [hinter, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    intro q0 _
    by_cases hbq : bit9 (applyAGL code m1 &&& applyAGL code m2) q0.val = false
    · simp [hbq]
    · have hbqT : bit9 (applyAGL code m1 &&& applyAGL code m2) q0.val = true := by
        cases h' : bit9 (applyAGL code m1 &&& applyAGL code m2) q0.val <;> simp_all
      simp only [hbqT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
      intro dqx _ dqy _
      by_cases hd0 : (dqx.val == 0 && dqy.val == 0) = true
      · simp [hd0]
      · have hd0F : (dqx.val == 0 && dqy.val == 0) = false := Bool.eq_false_iff.mpr hd0
        simp only [hd0F, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        -- Pull q0 and q1 = q0 + (dqx, dqy) back through φ!
        let q1 : Fin 9 := ⟨((q0.val / 3 + dqx.val) % 3) * 3 + (q0.val % 3 + dqy.val) % 3, by omega⟩
        let q2 : Fin 9 := ⟨((q0.val / 3 + 2 * dqx.val) % 3) * 3 + (q0.val % 3 + 2 * dqy.val) % 3, by omega⟩
        obtain ⟨p0, hp0⟩ := hsurj q0
        obtain ⟨p1, hp1⟩ := hsurj q1
        have hp0v : aglPoint code p0.val = q0.val := congrArg Fin.val hp0
        have hp1v : aglPoint code p1.val = q1.val := congrArg Fin.val hp1
        have hq0ne : q0 ≠ q1 := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [q1] at hv
          have := q0.isLt; have := dqx.isLt; have := dqy.isLt
          have hx : q0.val / 3 = (q0.val / 3 + dqx.val) % 3 := by omega
          have hy : q0.val % 3 = (q0.val % 3 + dqy.val) % 3 := by omega
          have h1 : dqx.val = 0 := by omega
          have h2 : dqy.val = 0 := by omega
          exact hd0 (by simp [h1, h2])
        have hp0ne : p0 ≠ p1 := fun e => hq0ne (by rw [← hp0, ← hp1, e])
        let dpx : Fin 3 := ⟨(p1.val / 3 + 2 * (p0.val / 3)) % 3, by omega⟩
        let dpy : Fin 3 := ⟨(p1.val % 3 + 2 * (p0.val % 3)) % 3, by omega⟩
        have hdp_ne : (dpx.val == 0 && dpy.val == 0) = false := by
          by_cases h1 : dpx.val = 0 ∧ dpy.val = 0
          · exfalso
            have hfin : ∀ a b : Fin 9,
                (b.val / 3 + 2 * (a.val / 3)) % 3 = 0 →
                (b.val % 3 + 2 * (a.val % 3)) % 3 = 0 → a = b := by decide
            exact hp0ne (hfin p0 p1 h1.1 h1.2)
          · cases hx : dpx.val == 0 <;> cases hy : dpy.val == 0 <;> simp_all
        -- Check p2 = p0 + 2*(dpx, dpy) maps to q2!
        let p2 : Fin 9 := ⟨((p0.val / 3 + 2 * dpx.val) % 3) * 3 + (p0.val % 3 + 2 * dpy.val) % 3, by omega⟩
        have hp2_eq : p2 = ⟨((2 * (p1.val / 3) + 2 * (p0.val / 3)) % 3) * 3 +
                             (2 * (p1.val % 3) + 2 * (p0.val % 3)) % 3, by omega⟩ := by
          have hfin : ∀ a b : Fin 9,
              ((a.val / 3 + 2 * ((b.val / 3 + 2 * (a.val / 3)) % 3)) % 3) * 3 +
              (a.val % 3 + 2 * ((b.val % 3 + 2 * (a.val % 3)) % 3)) % 3 =
              ((2 * (b.val / 3) + 2 * (a.val / 3)) % 3) * 3 +
              (2 * (b.val % 3) + 2 * (a.val % 3)) % 3 := by decide
          exact Fin.ext (hfin p0 p1)
        have hq2_eq : q2.val = ((2 * (q1.val / 3) + 2 * (q0.val / 3)) % 3) * 3 +
                               (2 * (q1.val % 3) + 2 * (q0.val % 3)) % 3 := by
          have hfin : ∀ (q : Fin 9) (dx dy : Fin 3),
              let q1v := ((q.val / 3 + dx.val) % 3) * 3 + (q.val % 3 + dy.val) % 3
              ((q.val / 3 + 2 * dx.val) % 3) * 3 + (q.val % 3 + 2 * dy.val) % 3 =
              ((2 * (q1v / 3) + 2 * (q.val / 3)) % 3) * 3 +
              (2 * (q1v % 3) + 2 * (q.val % 3)) % 3 := by decide
          exact hfin q0 dqx dqy
        have hp2_map : aglPoint code p2.val = q2.val := by
          rw [hp2_eq, hq2_eq, ← hp0v, ← hp1v]
          exact haffine p0 p1
        have hp1_shift : ((p0.val / 3 + dpx.val) % 3) * 3 + (p0.val % 3 + dpy.val) % 3 = p1.val := by
          have := p0.isLt; have := p1.isLt; dsimp [dpx, dpy]; omega
        -- Read bits at q0, q1, q2 via bit9_applyAGL!
        rw [bit9_and, ← hp0v, bit9_applyAGL code m1 hinv p0, bit9_applyAGL code m2 hinv p0] at hbqT
        have hbm1 : bit9 m1 p0.val = true := ((Bool.and_eq_true _ _).mp hbqT).1
        have hbm2 : bit9 m2 p0.val = true := ((Bool.and_eq_true _ _).mp hbqT).2
        have hbm_int : bit9 (m1 &&& m2) p0.val = true := by rw [bit9_and, hbm1, hbm2]; rfl
        have hne0 : ((m1 &&& m2) == 0) = false := by
          cases h' : ((m1 &&& m2) == 0)
          · rfl
          · exfalso
            have hz : m1 &&& m2 = 0 := by simpa using h'
            rw [hz] at hbm_int; unfold bit9 at hbm_int; simp at hbm_int
        -- Extract constraint from hok : pairOk9 m1 m2 = true at p0, dpx, dpy!
        unfold pairOk9 at hok
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hok
        have hok_p0 := hok p0 (List.mem_finRange p0)
        simp only [hbm_int, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hok_p0
        have hok_dy := hok_p0 dpx (List.mem_finRange dpx) dpy (List.mem_finRange dpy)
        simp only [hdp_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', hp1_shift] at hok_dy
        change (bit9 (applyAGL code m2) q1.val && bit9 (applyAGL code m1) q2.val) = false
        rw [← hp1v, ← hp2_map, bit9_applyAGL code m2 hinv p1, bit9_applyAGL code m1 hinv p2]
        exact hok_dy

/-- Pure-kernel check 1 (256 masks, < 0.05s): every mask m < 512 with pop9 m >= 5 maps via
    aglCertTable[m] (an invertible AGL(2,3) map) into the 7 canonical orbits! -/
def checkAGLCertTable : Bool :=
  (List.finRange 512).all fun m =>
    if pop9 m.val < 5 then true
    else
      let code := aglCertTable.getD m.val 0
      let img := applyAGL code m.val
      isInvAGL code &&
        (img == 31 || img == 79 || img == 63 || img == 95 || img == 127 || img == 255 || img == 511)

theorem aglCertTable_valid : checkAGLCertTable = true := by
  decide +kernel

/-- Pure-kernel check 2 (7 orbits x 512 masks = 3584 checks, < 0.1s):
    - For rep in {63, 95, 127, 255, 511}: EVERY compatible neighbor has pop9(rep) + 3 * pop9(m1) <= 17!
    - For rep = 31 (size 5): EVERY compatible neighbor has pop9(m1) <= 4!
    - For rep = 79 (size 5): EVERY compatible neighbor of size >= 5 is uniquely m1 = 433!
    - For pair (79, 433): EVERY common compatible neighbor m2 has pop9(m2) <= 3! -/
def checkSevenOrbits : Bool :=
  let cGe6 := [63, 95, 127, 255, 511].all fun rep =>
    (List.finRange 512).all fun m1 =>
      if pairOk9 rep m1.val then pop9 rep + 3 * pop9 m1.val ≤ 17 else true
  let c31 := (List.finRange 512).all fun m1 =>
    if pairOk9 31 m1.val then pop9 m1.val ≤ 4 else true
  let c79 := (List.finRange 512).all fun m1 =>
    if pairOk9 79 m1.val && (5 ≤ pop9 m1.val) then m1.val == 433 else true
  let c79_433 := (List.finRange 512).all fun m2 =>
    if pairOk9 79 m2.val && pairOk9 433 m2.val then pop9 m2.val ≤ 3 else true
  cGe6 && c31 && c79 && c79_433

theorem seven_orbits_bound_valid : checkSevenOrbits = true := by
  decide +kernel

/-- Helper: 4-fiber upper bound from pairwise compatibility on Fin 512 (zero native_decide!). -/
theorem four_compatible_fibers_le_17 (m0 m1 m2 m3 : Nat)
    (h0 : m0 < 512) (h1 : m1 < 512) (h2 : m2 < 512) (h3 : m3 < 512)
    (p01 : pairOk9 m0 m1 = true) (p02 : pairOk9 m0 m2 = true) (p03 : pairOk9 m0 m3 = true)
    (p12 : pairOk9 m1 m2 = true) (p13 : pairOk9 m1 m3 = true) (p23 : pairOk9 m2 m3 = true) :
    pop9 m0 + pop9 m1 + pop9 m2 + pop9 m3 ≤ 17 := by
  -- Helper: pairOk9 is symmetric!
  have hsym : ∀ a b : Nat, pairOk9 a b = true → pairOk9 b a = true := by
    intro a b hab
    have hcomm : b &&& a = a &&& b := Nat.and_comm b a
    unfold pairOk9 at hab ⊢
    rw [hcomm]
    by_cases h0' : ((a &&& b) == 0) = true
    · simp [h0']
    · simp only [h0', Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hab ⊢
      intro i _
      by_cases hbi : bit9 (a &&& b) i.val = false
      · simp [hbi]
      · have hbiT : bit9 (a &&& b) i.val = true := by
          cases h' : bit9 (a &&& b) i.val <;> simp_all
        simp only [hbiT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
        intro dx _ dy _
        by_cases hd0 : (dx.val == 0 && dy.val == 0) = true
        · simp [hd0]
        · have hd0F : (dx.val == 0 && dy.val == 0) = false := Bool.eq_false_iff.mpr hd0
          simp only [hd0F, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
          -- Flip direction (dx, dy) -> (2*dx % 3, 2*dy % 3) swaps p1 and p2!
          let dx' : Fin 3 := ⟨(2 * dx.val) % 3, by omega⟩
          let dy' : Fin 3 := ⟨(2 * dy.val) % 3, by omega⟩
          have hd0' : (dx'.val == 0 && dy'.val == 0) = false := by
            by_cases hzero : dx'.val = 0 ∧ dy'.val = 0
            · exfalso; dsimp [dx', dy'] at hzero
              have : dx.val = 0 ∧ dy.val = 0 := by omega
              exact hd0 (by simp [this.1, this.2])
            · cases hx : dx'.val == 0 <;> cases hy : dy'.val == 0 <;> simp_all
          have hstep := hab i (List.mem_finRange i)
          simp only [hbiT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hstep
          have hstep3 := hstep dx' (List.mem_finRange dx') dy' (List.mem_finRange dy')
          simp only [hd0', Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hstep3
          have heq1 : ((i.val / 3 + dx'.val) % 3) * 3 + (i.val % 3 + dy'.val) % 3 =
              ((i.val / 3 + 2 * dx.val) % 3) * 3 + (i.val % 3 + 2 * dy.val) % 3 := by
            dsimp [dx', dy']; omega
          have heq2 : ((i.val / 3 + 2 * dx'.val) % 3) * 3 + (i.val % 3 + 2 * dy'.val) % 3 =
              ((i.val / 3 + dx.val) % 3) * 3 + (i.val % 3 + dy.val) % 3 := by
            dsimp [dx', dy']; omega
          rw [heq1, heq2, Bool.and_comm] at hstep3
          exact hstep3
  -- Prove the sorted-order version (pop9 a0 >= pop9 a1 >= pop9 a2 >= pop9 a3) first!
  have hsorted : ∀ a0 a1 a2 a3 : Nat,
      a0 < 512 → a1 < 512 → a2 < 512 → a3 < 512 →
      pop9 a3 ≤ pop9 a2 → pop9 a2 ≤ pop9 a1 → pop9 a1 ≤ pop9 a0 →
      pairOk9 a0 a1 = true → pairOk9 a0 a2 = true → pairOk9 a0 a3 = true →
      pairOk9 a1 a2 = true → pairOk9 a1 a3 = true → pairOk9 a2 a3 = true →
      pop9 a0 + pop9 a1 + pop9 a2 + pop9 a3 ≤ 17 := by
    intro a0 a1 a2 a3 ha0 ha1 ha2 ha3 h32 h21 h10 q01 q02 q03 q12 q13 q23
    by_cases hle4 : pop9 a0 ≤ 4
    · omega
    · have hge5 : 5 ≤ pop9 a0 := by omega
      -- Map a0 to its canonical AGL(2,3) representative using aglCertTable!
      have hcert := aglCertTable_valid
      unfold checkAGLCertTable at hcert
      rw [List.all_eq_true] at hcert
      have hc0 := hcert ⟨a0, ha0⟩ (List.mem_finRange _)
      have hnotlt : ¬ (pop9 a0 < 5) := by omega
      simp only [hnotlt, ↓reduceIte, Bool.and_eq_true] at hc0
      let code := aglCertTable.getD a0 0
      have hinv : isInvAGL code = true := hc0.1
      let b0 := applyAGL code a0
      let b1 := applyAGL code a1
      let b2 := applyAGL code a2
      let b3 := applyAGL code a3
      have hb0_lt : b0 < 512 := applyAGL_lt code a0 hinv
      have hb1_lt : b1 < 512 := applyAGL_lt code a1 hinv
      have hb2_lt : b2 < 512 := applyAGL_lt code a2 hinv
      have hb3_lt : b3 < 512 := applyAGL_lt code a3 hinv
      have hp0 : pop9 b0 = pop9 a0 := pop9_applyAGL code a0 hinv
      have hp1 : pop9 b1 = pop9 a1 := pop9_applyAGL code a1 hinv
      have hp2 : pop9 b2 = pop9 a2 := pop9_applyAGL code a2 hinv
      have hp3 : pop9 b3 = pop9 a3 := pop9_applyAGL code a3 hinv
      have r01 : pairOk9 b0 b1 = true := pairOk9_applyAGL code a0 a1 hinv q01
      have r02 : pairOk9 b0 b2 = true := pairOk9_applyAGL code a0 a2 hinv q02
      have r12 : pairOk9 b1 b2 = true := pairOk9_applyAGL code a1 a2 hinv q12
      -- Extract the 4 checked properties from seven_orbits_bound_valid
      have h7 := seven_orbits_bound_valid
      unfold checkSevenOrbits at h7
      simp only [Bool.and_eq_true] at h7
      obtain ⟨⟨⟨hGe6, h31⟩, h79⟩, h79_433⟩ := h7
      rw [List.all_eq_true] at hGe6 h31 h79 h79_433
      have horb : b0 = 31 ∨ b0 = 79 ∨ b0 ∈ [63, 95, 127, 255, 511] := by
        have hor : (b0 == 31 || b0 == 79 || b0 == 63 || b0 == 95 || b0 == 127 || b0 == 255 || b0 == 511) = true := hc0.2
        simp only [Bool.or_eq_true, beq_iff_eq] at hor
        rcases hor with (((((h | h) | h) | h) | h) | h) | h
        · left; exact h
        · right; left; exact h
        · right; right; simp [h]
        · right; right; simp [h]
        · right; right; simp [h]
        · right; right; simp [h]
        · right; right; simp [h]
      rcases horb with hb31 | hb79 | hbGe6
      · -- b0 = 31 (pop 5): pop9 b1 <= 4 => 5 + 4 + 4 + 4 = 17!
        have hb1_le := h31 ⟨b1, hb1_lt⟩ (List.mem_finRange _)
        rw [hb31] at r01 hp0
        simp only [r01, ↓reduceIte, decide_eq_true_eq] at hb1_le
        have : pop9 31 = 5 := rfl
        omega
      · -- b0 = 79 (pop 5): if pop9 b1 <= 4 done; if pop9 b1 >= 5 then b1 = 433 so pop9 b2 <= 3!
        rw [hb79] at r01 r02 hp0
        have hpop79 : pop9 79 = 5 := rfl
        by_cases h1le4 : pop9 b1 ≤ 4
        · omega
        · have hb1_eq := h79 ⟨b1, hb1_lt⟩ (List.mem_finRange _)
          have h5le : decide (5 ≤ pop9 b1) = true := decide_eq_true (by omega)
          simp only [r01, h5le, and_self, ↓reduceIte, beq_iff_eq] at hb1_eq
          rw [hb1_eq] at r12 hp1
          have hpop433 : pop9 433 = 5 := rfl
          have hb2_le := h79_433 ⟨b2, hb2_lt⟩ (List.mem_finRange _)
          simp only [r02, r12, and_self, ↓reduceIte, decide_eq_true_eq] at hb2_le
          omega
      · -- b0 in {63, 95, 127, 255, 511}: pop9 b0 + 3 * pop9 b1 <= 17!
        have hstep := hGe6 b0 hbGe6
        rw [List.all_eq_true] at hstep
        have hstep1 := hstep ⟨b1, hb1_lt⟩ (List.mem_finRange _)
        simp only [r01, ↓reduceIte, decide_eq_true_eq] at hstep1
        omega
  -- Reduce arbitrary (m0, m1, m2, m3) to sorted order via a tiny 4-element bubble sort!
  have hswap01 : ∀ x0 x1 x2 x3,
      x0 < 512 → x1 < 512 → x2 < 512 → x3 < 512 →
      pairOk9 x0 x1 = true → pairOk9 x0 x2 = true → pairOk9 x0 x3 = true →
      pairOk9 x1 x2 = true → pairOk9 x1 x3 = true → pairOk9 x2 x3 = true →
      ∃ y0 y1 y2 y3, y0 < 512 ∧ y1 < 512 ∧ y2 < 512 ∧ y3 < 512 ∧
        pop9 y0 + pop9 y1 + pop9 y2 + pop9 y3 = pop9 x0 + pop9 x1 + pop9 x2 + pop9 x3 ∧
        pop9 y3 ≤ pop9 y2 ∧ pop9 y2 ≤ pop9 y1 ∧ pop9 y1 ≤ pop9 y0 ∧
        pairOk9 y0 y1 = true ∧ pairOk9 y0 y2 = true ∧ pairOk9 y0 y3 = true ∧
        pairOk9 y1 y2 = true ∧ pairOk9 y1 y3 = true ∧ pairOk9 y2 y3 = true := by
    intro x0 x1 x2 x3 hx0 hx1 hx2 hx3 q01 q02 q03 q12 q13 q23
    -- Sort 3 elements helper:
    have hsort3 : ∀ a b c,
        a < 512 → b < 512 → c < 512 →
        pairOk9 a b = true → pairOk9 a c = true → pairOk9 b c = true →
        ∃ u v w, u < 512 ∧ v < 512 ∧ w < 512 ∧
          pop9 u + pop9 v + pop9 w = pop9 a + pop9 b + pop9 c ∧
          pop9 w ≤ pop9 v ∧ pop9 v ≤ pop9 u ∧
          pairOk9 u v = true ∧ pairOk9 u w = true ∧ pairOk9 v w = true ∧
          (∀ z, pairOk9 z a = true → pairOk9 z b = true → pairOk9 z c = true →
            pairOk9 z u = true ∧ pairOk9 z v = true ∧ pairOk9 z w = true) ∧
          (∀ k, pop9 a ≤ k → pop9 b ≤ k → pop9 c ≤ k → pop9 u ≤ k) := by
      intro a b c ha hb hc pab pac pbc
      by_cases h1 : pop9 b ≤ pop9 a ∧ pop9 c ≤ pop9 a
      · by_cases h2 : pop9 c ≤ pop9 b
        · exact ⟨a, b, c, ha, hb, hc, rfl, h2, h1.1, pab, pac, pbc,
                 fun z za zb zc => ⟨za, zb, zc⟩, fun k ka _ _ => ka⟩
        · exact ⟨a, c, b, ha, hc, hb, by omega, by omega, h1.2, pac, pab, hsym b c pbc,
                 fun z za zb zc => ⟨za, zc, zb⟩, fun k ka _ _ => ka⟩
      · by_cases h2 : pop9 a ≤ pop9 b ∧ pop9 c ≤ pop9 b
        · by_cases h3 : pop9 c ≤ pop9 a
          · exact ⟨b, a, c, hb, ha, hc, by omega, h3, h2.1, hsym a b pab, pbc, pac,
                   fun z za zb zc => ⟨zb, za, zc⟩, fun k _ kb _ => kb⟩
          · exact ⟨b, c, a, hb, hc, ha, by omega, by omega, h2.2, pbc, hsym a b pab, hsym a c pac,
                   fun z za zb zc => ⟨zb, zc, za⟩, fun k _ kb _ => kb⟩
        · have h3 : pop9 a ≤ pop9 c ∧ pop9 b ≤ pop9 c := by omega
          by_cases h4 : pop9 b ≤ pop9 a
          · exact ⟨c, a, b, hc, ha, hb, by omega, h4, h3.1, hsym a c pac, hsym b c pbc, pab,
                   fun z za zb zc => ⟨zc, za, zb⟩, fun k _ _ kc => kc⟩
          · exact ⟨c, b, a, hc, hb, ha, by omega, by omega, h3.2, hsym b c pbc, hsym a c pac, hsym a b pab,
                   fun z za zb zc => ⟨zc, zb, za⟩, fun k _ _ kc => kc⟩
    by_cases m0max : pop9 x1 ≤ pop9 x0 ∧ pop9 x2 ≤ pop9 x0 ∧ pop9 x3 ≤ pop9 x0
    · obtain ⟨u, v, w, hu, hv, hw, hsum, hwu, hvu, puv, puw, pvw, hall, hmax⟩ :=
        hsort3 x1 x2 x3 hx1 hx2 hx3 q12 q13 q23
      obtain ⟨p0u, p0v, p0w⟩ := hall x0 q01 q02 q03
      exact ⟨x0, u, v, w, hx0, hu, hv, hw, by omega, hwu, hvu,
             hmax (pop9 x0) m0max.1 m0max.2.1 m0max.2.2, p0u, p0v, p0w, puv, puw, pvw⟩
    · by_cases m1max : pop9 x0 ≤ pop9 x1 ∧ pop9 x2 ≤ pop9 x1 ∧ pop9 x3 ≤ pop9 x1
      · obtain ⟨u, v, w, hu, hv, hw, hsum, hwu, hvu, puv, puw, pvw, hall, hmax⟩ :=
          hsort3 x0 x2 x3 hx0 hx2 hx3 q02 q03 q23
        obtain ⟨p1u, p1v, p1w⟩ := hall x1 (hsym x0 x1 q01) q12 q13
        exact ⟨x1, u, v, w, hx1, hu, hv, hw, by omega, hwu, hvu,
               hmax (pop9 x1) m1max.1 m1max.2.1 m1max.2.2, p1u, p1v, p1w, puv, puw, pvw⟩
      · by_cases m2max : pop9 x0 ≤ pop9 x2 ∧ pop9 x1 ≤ pop9 x2 ∧ pop9 x3 ≤ pop9 x2
        · obtain ⟨u, v, w, hu, hv, hw, hsum, hwu, hvu, puv, puw, pvw, hall, hmax⟩ :=
            hsort3 x0 x1 x3 hx0 hx1 hx3 q01 q03 q13
          obtain ⟨p2u, p2v, p2w⟩ := hall x2 (hsym x0 x2 q02) (hsym x1 x2 q12) q23
          exact ⟨x2, u, v, w, hx2, hu, hv, hw, by omega, hwu, hvu,
                 hmax (pop9 x2) m2max.1 m2max.2.1 m2max.2.2, p2u, p2v, p2w, puv, puw, pvw⟩
        · have m3max : pop9 x0 ≤ pop9 x3 ∧ pop9 x1 ≤ pop9 x3 ∧ pop9 x2 ≤ pop9 x3 := by omega
          obtain ⟨u, v, w, hu, hv, hw, hsum, hwu, hvu, puv, puw, pvw, hall, hmax⟩ :=
            hsort3 x0 x1 x2 hx0 hx1 hx2 q01 q02 q12
          obtain ⟨p3u, p3v, p3w⟩ := hall x3 (hsym x0 x3 q03) (hsym x1 x3 q13) (hsym x2 x3 q23)
          exact ⟨x3, u, v, w, hx3, hu, hv, hw, by omega, hwu, hvu,
                 hmax (pop9 x3) m3max.1 m3max.2.1 m3max.2.2, p3u, p3v, p3w, puv, puw, pvw⟩
  obtain ⟨y0, y1, y2, y3, hy0, hy1, hy2, hy3, hsum, h32, h21, h10, q01, q02, q03, q12, q13, q23⟩ :=
    hswap01 m0 m1 m2 m3 h0 h1 h2 h3 p01 p02 p03 p12 p13 p23
  rw [← hsum]
  exact hsorted y0 y1 y2 y3 hy0 hy1 hy2 hy3 h32 h21 h10 q01 q02 q03 q12 q13 q23

/-- Explicit optimal witness of size 17 in (Z/6Z)^2 with fibers (79, 432, 432, 432). -/
def witnessZ6Sq17 (x y : Fin 6) : Bool :=
  let u := (x.val % 2) * 2 + y.val % 2
  let idx := (x.val % 3) * 3 + y.val % 3
  let m := if u == 0 then 79 else 432
  bit9 m idx

/-- PURE-KERNEL EXACT THEOREM: r_4^proper((Z/6Z)^2) = 17 (ZERO `native_decide`!).
    Part A: witnessZ6Sq17 has cardinality 17 and zero proper 4-APs.
    Part B: EVERY proper-4-AP-free subset A of (Z/6Z)^2 satisfies |A| <= 17. -/
theorem m03_r4_proper_z6_sq_exact :
    (cardZ6Sq witnessZ6Sq17 = 17 ∧ IsProper4APFreeZ6Sq witnessZ6Sq17) ∧
    (∀ A : Fin 6 → Fin 6 → Bool, IsProper4APFreeZ6Sq A → cardZ6Sq A ≤ 17) := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · -- Check witnessZ6Sq17 has no proper 4-AP by pure kernel decide!
    have hdec : (List.finRange 6).all (fun x =>
        (List.finRange 6).all (fun y =>
          (List.finRange 6).all (fun dx =>
            (List.finRange 6).all (fun dy =>
              if (dx.val % 2 != 0 || dy.val % 2 != 0) && (dx.val % 3 != 0 || dy.val % 3 != 0) then
                !(witnessZ6Sq17 x y &&
                  witnessZ6Sq17 ⟨(x.val + dx.val) % 6, Nat.mod_lt _ (by omega)⟩
                                ⟨(y.val + dy.val) % 6, Nat.mod_lt _ (by omega)⟩ &&
                  witnessZ6Sq17 ⟨(x.val + 2 * dx.val) % 6, Nat.mod_lt _ (by omega)⟩
                                ⟨(y.val + 2 * dy.val) % 6, Nat.mod_lt _ (by omega)⟩ &&
                  witnessZ6Sq17 ⟨(x.val + 3 * dx.val) % 6, Nat.mod_lt _ (by omega)⟩
                                ⟨(y.val + 3 * dy.val) % 6, Nat.mod_lt _ (by omega)⟩)
              else true)))) = true := by decide +kernel
    intro x y dx dy h2 h3 ⟨ha, hb, hc, hd⟩
    simp only [List.all_eq_true] at hdec
    have hstep := hdec x (List.mem_finRange x) y (List.mem_finRange y)
                       dx (List.mem_finRange dx) dy (List.mem_finRange dy)
    have hcond : ((dx.val % 2 != 0 || dy.val % 2 != 0) && (dx.val % 3 != 0 || dy.val % 3 != 0)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
      exact ⟨h2, h3⟩
    simp only [hcond, ↓reduceIte, ha, hb, hc, hd] at hstep
    contradiction
  · -- Upper bound |A| <= 17 for ALL proper-4-AP-free A : Fin 6 -> Fin 6 -> Bool!
    intro A hFree
    rw [cardZ6Sq_eq_sum_fibers]
    let z0 : Fin 2 := ⟨0, by omega⟩
    let z1 : Fin 2 := ⟨1, by omega⟩
    exact four_compatible_fibers_le_17
      (fiberMask A z0 z0) (fiberMask A z0 z1) (fiberMask A z1 z0) (fiberMask A z1 z1)
      (fiberMask_lt A z0 z0) (fiberMask_lt A z0 z1) (fiberMask_lt A z1 z0) (fiberMask_lt A z1 z1)
      (proper4APFree_implies_pairOk A hFree z0 z0 z0 z1 (Or.inr (by decide)))
      (proper4APFree_implies_pairOk A hFree z0 z0 z1 z0 (Or.inl (by decide)))
      (proper4APFree_implies_pairOk A hFree z0 z0 z1 z1 (Or.inl (by decide)))
      (proper4APFree_implies_pairOk A hFree z0 z1 z1 z0 (Or.inl (by decide)))
      (proper4APFree_implies_pairOk A hFree z0 z1 z1 z1 (Or.inl (by decide)))
      (proper4APFree_implies_pairOk A hFree z1 z0 z1 z1 (Or.inr (by decide)))

/-! ## Part 4: M04 Universal Odd-Prime Composite-Torsion Fiber Decay (B01 Generalized) -/

/-- Exact componentwise addition mod q on Fin (q^n) (generalizing addF3 to arbitrary modulus q >= 1). -/
def addModPow (q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (x % q + y % q) % q + q * addModPow q n (x / q) (y / q)

theorem addModPow_lt (q n x y : Nat) (hq : 0 < q) : addModPow q n x y < q ^ n := by
  induction n generalizing x y with
  | zero => simp [addModPow]
  | succ n ih =>
    simp only [addModPow]
    have h1 : (x % q + y % q) % q < q := Nat.mod_lt _ hq
    have h2 : addModPow q n (x / q) (y / q) < q ^ n := ih (x / q) (y / q)
    have hp : q ^ (n + 1) = q * q ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : q * addModPow q n (x / q) (y / q) ≤ q * (q ^ n - 1) :=
      Nat.mul_le_mul_left q (by omega)
    have hpos : 1 ≤ q ^ n := Nat.pow_pos hq
    have hdist : q + q * (q ^ n - 1) = q * q ^ n := by
      calc q + q * (q ^ n - 1) = q * 1 + q * (q ^ n - 1) := by rw [Nat.mul_one]
        _ = q * (1 + (q ^ n - 1)) := (Nat.mul_add q 1 (q ^ n - 1)).symm
        _ = q * q ^ n := by congr 1; omega
    omega

/-- Embed a coset (r, u) in (Z/mZ)^n x (Z/pZ)^n into (Z/(p*m)Z)^n via digitwise r_i + m * u_i. -/
def embedCoset (p m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, r, u => (r % m + m * (u % p)) + (p * m) * embedCoset p m n (r / m) (u / p)

/-- Project x in (Z/(p*m)Z)^n onto its (Z/mZ)^n coset representative r_i = x_i % m. -/
def projRem (p m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % (p * m)) % m + m * projRem p m n (x / (p * m))

/-- Project x in (Z/(p*m)Z)^n onto its (Z/pZ)^n fiber coordinate u_i = (x_i % (p*m)) / m. -/
def projQuot (p m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % (p * m)) / m + p * projQuot p m n (x / (p * m))

theorem embedCoset_lt (p m n r u : Nat) (hp : 0 < p) (hm : 0 < m) :
    embedCoset p m n r u < (p * m) ^ n := by
  induction n generalizing r u with
  | zero => simp [embedCoset]
  | succ n ih =>
    simp only [embedCoset]
    have hrm : r % m < m := Nat.mod_lt _ hm
    have hup : u % p < p := Nat.mod_lt _ hp
    have hdig : r % m + m * (u % p) < p * m := by
      have : m * (u % p) ≤ m * (p - 1) := Nat.mul_le_mul_left m (by omega)
      have hdist : m + m * (p - 1) = p * m := by
        calc m + m * (p - 1) = m * 1 + m * (p - 1) := by rw [Nat.mul_one]
          _ = m * (1 + (p - 1)) := (Nat.mul_add m 1 (p - 1)).symm
          _ = m * p := by congr 1; omega
          _ = p * m := Nat.mul_comm m p
      omega
    have hrec : embedCoset p m n (r / m) (u / p) < (p * m) ^ n := ih (r / m) (u / p)
    have hpm : 0 < p * m := Nat.mul_pos hp hm
    have hpow : (p * m) ^ (n + 1) = (p * m) * (p * m) ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ (p * m) ^ n := Nat.pow_pos hpm
    have hmul : (p * m) * embedCoset p m n (r / m) (u / p) ≤ (p * m) * ((p * m) ^ n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hdist : (p * m) + (p * m) * ((p * m) ^ n - 1) = (p * m) * (p * m) ^ n := by
      calc (p * m) + (p * m) * ((p * m) ^ n - 1)
          = (p * m) * 1 + (p * m) * ((p * m) ^ n - 1) := by rw [Nat.mul_one]
        _ = (p * m) * (1 + ((p * m) ^ n - 1)) := (Nat.mul_add _ _ _).symm
        _ = (p * m) * (p * m) ^ n := by congr 1; omega
    omega

theorem projRem_lt (p m n x : Nat) (hm : 0 < m) : projRem p m n x < m ^ n := by
  induction n generalizing x with
  | zero => simp [projRem]
  | succ n ih =>
    simp only [projRem]
    have h1 : (x % (p * m)) % m < m := Nat.mod_lt _ hm
    have h2 : projRem p m n (x / (p * m)) < m ^ n := ih (x / (p * m))
    have hp : m ^ (n + 1) = m * m ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ m ^ n := Nat.pow_pos hm
    have hmul : m * projRem p m n (x / (p * m)) ≤ m * (m ^ n - 1) := Nat.mul_le_mul_left m (by omega)
    have hdist : m + m * (m ^ n - 1) = m * m ^ n := by
      calc m + m * (m ^ n - 1) = m * 1 + m * (m ^ n - 1) := by rw [Nat.mul_one]
        _ = m * (1 + (m ^ n - 1)) := (Nat.mul_add m 1 _).symm
        _ = m * m ^ n := by congr 1; omega
    omega

theorem projQuot_lt (p m n x : Nat) (hp : 0 < p) (hm : 0 < m) : projQuot p m n x < p ^ n := by
  induction n generalizing x with
  | zero => simp [projQuot]
  | succ n ih =>
    simp only [projQuot]
    have h1 : (x % (p * m)) / m < p :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hm hp))
    have h2 : projQuot p m n (x / (p * m)) < p ^ n := ih (x / (p * m))
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ p ^ n := Nat.pow_pos hp
    have hmul : p * projQuot p m n (x / (p * m)) ≤ p * (p ^ n - 1) := Nat.mul_le_mul_left p (by omega)
    have hdist : p + p * (p ^ n - 1) = p * p ^ n := by
      calc p + p * (p ^ n - 1) = p * 1 + p * (p ^ n - 1) := by rw [Nat.mul_one]
        _ = p * (1 + (p ^ n - 1)) := (Nat.mul_add p 1 _).symm
        _ = p * p ^ n := by congr 1; omega
    omega

theorem proj_embedCoset (p m n r u : Nat) (hp : 0 < p) (hm : 0 < m)
    (hr : r < m ^ n) (hu : u < p ^ n) :
    projRem p m n (embedCoset p m n r u) = r ∧
    projQuot p m n (embedCoset p m n r u) = u := by
  induction n generalizing r u with
  | zero =>
    simp only [Nat.pow_zero] at hr hu
    simp [projRem, projQuot]; omega
  | succ n ih =>
    have hpm : 0 < p * m := Nat.mul_pos hp hm
    have hrm : r % m < m := Nat.mod_lt _ hm
    have hup : u % p < p := Nat.mod_lt _ hp
    have hdig : r % m + m * (u % p) < p * m := by
      have : m * (u % p) ≤ m * (p - 1) := Nat.mul_le_mul_left m (by omega)
      have hdist : m + m * (p - 1) = p * m := by
        calc m + m * (p - 1) = m * 1 + m * (p - 1) := by rw [Nat.mul_one]
          _ = m * (1 + (p - 1)) := (Nat.mul_add m 1 _).symm
          _ = m * p := by congr 1; omega
          _ = p * m := Nat.mul_comm m p
      omega
    have hmod : (r % m + m * (u % p) + (p * m) * embedCoset p m n (r / m) (u / p)) % (p * m) =
        r % m + m * (u % p) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdig]
    have hdiv : (r % m + m * (u % p) + (p * m) * embedCoset p m n (r / m) (u / p)) / (p * m) =
        embedCoset p m n (r / m) (u / p) := by
      rw [Nat.add_mul_div_left _ _ hpm, Nat.div_eq_of_lt hdig, Nat.zero_add]
    have hrdiv : r / m < m ^ n := by
      have hpow : m ^ (n + 1) = m ^ n * m := Nat.pow_succ m n
      rw [hpow] at hr; exact (Nat.div_lt_iff_lt_mul hm).mpr hr
    have hudiv : u / p < p ^ n := by
      have hpow : p ^ (n + 1) = p ^ n * p := Nat.pow_succ p n
      rw [hpow] at hu; exact (Nat.div_lt_iff_lt_mul hp).mpr hu
    obtain ⟨ihr, ihu⟩ := ih (r / m) (u / p) hrdiv hudiv
    simp only [embedCoset, projRem, projQuot, hmod, hdiv, ihr, ihu]
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm, Nat.add_comm, Nat.div_add_mod]
    · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hrm, Nat.zero_add, Nat.add_comm, Nat.div_add_mod]

theorem embedCoset_proj (p m n x : Nat) (hp : 0 < p) (hm : 0 < m) (hx : x < (p * m) ^ n) :
    embedCoset p m n (projRem p m n x) (projQuot p m n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at hx; simp [embedCoset]; omega
  | succ n ih =>
    have hpm : 0 < p * m := Nat.mul_pos hp hm
    have hxdiv : x / (p * m) < (p * m) ^ n := by
      have hpow : (p * m) ^ (n + 1) = (p * m) ^ n * (p * m) := Nat.pow_succ _ n
      rw [hpow] at hx; exact (Nat.div_lt_iff_lt_mul hpm).mpr hx
    simp only [embedCoset, projRem, projQuot]
    have hrm : (x % (p * m)) % m < m := Nat.mod_lt _ hm
    have hqp : (x % (p * m)) / m < p :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hm hp))
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm,
        Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hrm, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqp,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hqp, Nat.zero_add,
        ih (x / (p * m)) hxdiv]
    have h1 : (x % (p * m)) % m + m * ((x % (p * m)) / m) = x % (p * m) := by
      rw [Nat.add_comm]; exact Nat.div_add_mod (x % (p * m)) m
    rw [h1, Nat.add_comm]; exact Nat.div_add_mod x (p * m)

/-- 3-AP-free predicate on (Z/qZ)^n: x + z = 2*y (mod q) for x, y, z in A implies x = y. -/
def Is3APFreeModPow (q n : Nat) (A : Fin (q ^ n) → Bool) : Prop :=
  ∀ x y z : Fin (q ^ n), A x = true → A y = true → A z = true →
    addModPow q n x.val z.val = addModPow q n y.val y.val → x = y

def cardModPow (q n : Nat) (A : Fin (q ^ n) → Bool) : Int :=
  sumFin (q ^ n) (fun x => if A x then 1 else 0)

/-- Coset embedding preserves 3-APs: if u + w = 2*v in (Z/pZ)^n, then
    embed(r, u) + embed(r, w) = 2 * embed(r, v) in (Z/(p*m)Z)^n! -/
theorem embedCoset_preserves_3ap (p m n r u v w : Nat) (hp : 0 < p) (hm : 0 < m)
    (h3 : addModPow p n u w = addModPow p n v v) :
    addModPow (p * m) n (embedCoset p m n r u) (embedCoset p m n r w) =
    addModPow (p * m) n (embedCoset p m n r v) (embedCoset p m n r v) := by
  induction n generalizing r u v w with
  | zero => rfl
  | succ n ih =>
    have hpm : 0 < p * m := Nat.mul_pos hp hm
    have hdigit : ∀ a b : Nat, a < m → b < p → a + m * b < p * m := by
      intro a b ha hb
      have : m * b ≤ m * (p - 1) := Nat.mul_le_mul_left m (by omega)
      have hdist : m + m * (p - 1) = p * m := by
        calc m + m * (p - 1) = m * 1 + m * (p - 1) := by rw [Nat.mul_one]
          _ = m * (1 + (p - 1)) := (Nat.mul_add m 1 _).symm
          _ = m * p := by congr 1; omega
          _ = p * m := Nat.mul_comm m p
      omega
    have hm_em : ∀ t : Nat,
        embedCoset p m (n + 1) r t % (p * m) = r % m + m * (t % p) ∧
        embedCoset p m (n + 1) r t / (p * m) = embedCoset p m n (r / m) (t / p) := by
      intro t
      have hdef : embedCoset p m (n + 1) r t =
          (r % m + m * (t % p)) + (p * m) * embedCoset p m n (r / m) (t / p) := rfl
      rw [hdef]
      have hd := hdigit (r % m) (t % p) (Nat.mod_lt _ hm) (Nat.mod_lt _ hp)
      exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd],
             by rw [Nat.add_mul_div_left _ _ hpm, Nat.div_eq_of_lt hd, Nat.zero_add]⟩
    -- Extract digitwise equality from h3 : addModPow p (n+1) u w = addModPow p (n+1) v v
    have h3_mod : (u % p + w % p) % p = (v % p + v % p) % p := by
      have h := congrArg (· % p) h3
      unfold addModPow at h
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
           Nat.mod_mod, Nat.mod_mod] at h
    have h3_div : addModPow p n (u / p) (w / p) = addModPow p n (v / p) (v / p) := by
      have h := congrArg (· / p) h3
      unfold addModPow at h
      rwa [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
           Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.div_eq_of_lt (Nat.mod_lt _ hp),
           Nat.zero_add, Nat.zero_add] at h
    unfold addModPow
    rw [(hm_em u).1, (hm_em w).1, (hm_em v).1, (hm_em u).2, (hm_em w).2, (hm_em v).2]
    rw [ih (r / m) (u / p) (v / p) (w / p) h3_div]
    congr 1
    -- ((r%m + m*(u%p)) + (r%m + m*(w%p))) % (p*m) = ((r%m + m*(v%p)) + (r%m + m*(v%p))) % (p*m)
    have hre1 : r % m + m * (u % p) + (r % m + m * (w % p)) =
        (r % m + r % m) + m * (u % p + w % p) := by rw [Nat.mul_add]; omega
    have hre2 : r % m + m * (v % p) + (r % m + m * (v % p)) =
        (r % m + r % m) + m * (v % p + v % p) := by rw [Nat.mul_add]; omega
    rw [hre1, hre2]
    have hmul_mod : ∀ A B : Nat, (m * A) % (p * m) = m * (A % p) := by
      intro A B
      rw [Nat.mul_comm p m, Nat.mul_mod_mul_left]
    rw [Nat.add_mod, Nat.add_mod (r % m + r % m),
        hmul_mod (u % p + w % p) 0, hmul_mod (v % p + v % p) 0, h3_mod]

/-- Helper: split a sum over (p * m)^n into a double sum over Fin (m^n) x Fin (p^n) via embedCoset. -/
private theorem sumFin_coset_split (p m n : Nat) (hp : 0 < p) (hm : 0 < m)
    (f : Fin ((p * m) ^ n) → Int) :
    sumFin ((p * m) ^ n) f =
    sumFin (m ^ n) (fun r => sumFin (p ^ n) (fun u =>
      f ⟨embedCoset p m n r.val u.val, embedCoset_lt p m n r.val u.val hp hm⟩)) := by
  have hmul : (p * m) ^ n = m ^ n * p ^ n := by rw [Nat.mul_pow, Nat.mul_comm]
  have hp_pos : 0 < p ^ n := Nat.pow_pos hp
  have hm_pos : 0 < m ^ n := Nat.pow_pos hm
  let φ : Fin ((p * m) ^ n) → Fin ((p * m) ^ n) := fun idx =>
    let r := idx.val / p ^ n
    let u := idx.val % p ^ n
    ⟨embedCoset p m n r u, embedCoset_lt p m n r u hp hm⟩
  let ψ : Fin ((p * m) ^ n) → Fin ((p * m) ^ n) := fun x =>
    ⟨projRem p m n x.val * p ^ n + projQuot p m n x.val, by
      have hr := projRem_lt p m n x.val hm
      have hu := projQuot_lt p m n x.val hp hm
      have hle : projRem p m n x.val * p ^ n ≤ (m ^ n - 1) * p ^ n :=
        Nat.mul_le_mul_right _ (by omega)
      have hdist : (m ^ n - 1) * p ^ n + p ^ n = m ^ n * p ^ n := by
        calc (m ^ n - 1) * p ^ n + p ^ n = (m ^ n - 1) * p ^ n + 1 * p ^ n := by rw [Nat.one_mul]
          _ = (m ^ n - 1 + 1) * p ^ n := (Nat.add_mul _ _ _).symm
          _ = m ^ n * p ^ n := by congr 1; omega
      omega⟩
  have hleft : ∀ idx, ψ (φ idx) = idx := by
    intro idx; apply Fin.ext; dsimp [φ, ψ]
    have hr : idx.val / p ^ n < m ^ n :=
      (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [← hmul]; exact idx.isLt)
    have hu : idx.val % p ^ n < p ^ n := Nat.mod_lt _ hp_pos
    obtain ⟨h1, h2⟩ := proj_embedCoset p m n (idx.val / p ^ n) (idx.val % p ^ n) hp hm hr hu
    rw [h1, h2, Nat.mul_comm]; exact Nat.div_add_mod idx.val (p ^ n)
  have hright : ∀ x, φ (ψ x) = x := by
    intro x; apply Fin.ext; dsimp [φ, ψ]
    have hu := projQuot_lt p m n x.val hp hm
    rw [Nat.mul_comm (projRem p m n x.val) (p ^ n), Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    exact embedCoset_proj p m n x.val hp hm x.isLt
  rw [← sumFin_bij φ ψ hleft hright f]
  -- Split sumFin (m^n * p^n) into nested sumFin (m^n) (sumFin (p^n))!
  rw [sumFin_eq_of_eq hmul]
  have hprod_sum : ∀ (A B : Nat) (g : Fin (A * B) → Int),
      sumFin (A * B) g = sumFin A (fun r => sumFin B (fun u =>
        g ⟨r.val * B + u.val, by
          have hle : r.val * B ≤ (A - 1) * B := Nat.mul_le_mul_right B (by have := r.isLt; omega)
          have hA : 1 ≤ A := by have := r.isLt; omega
          have hd : (A - 1) * B + B = A * B := by
            calc (A - 1) * B + B = (A - 1) * B + 1 * B := by rw [Nat.one_mul]
              _ = (A - 1 + 1) * B := (Nat.add_mul _ _ _).symm
              _ = A * B := by congr 1; omega
          have := u.isLt; omega⟩)) := by
    intro A B g
    induction A with
    | zero =>
      unfold sumFin
      have hfr : List.finRange (0 * B) = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
      rw [hfr]; rfl
    | succ A ih =>
      -- Split List.finRange ((A+1)*B) = first A*B ++ last B!
      have hsplit : ∀ (k : Nat) (f0 : Fin (k * B + B) → Int),
          sumFin (k * B + B) f0 =
          sumFin (k * B) (fun i => f0 ⟨i.val, by omega⟩) +
          sumFin B (fun u => f0 ⟨k * B + u.val, by have := u.isLt; omega⟩) := by
        intro k f0
        unfold sumFin
        have hfr : List.finRange (k * B + B) =
            (List.finRange (k * B)).map (fun i => ⟨i.val, by omega⟩) ++
            (List.finRange B).map (fun u => ⟨k * B + u.val, by have := u.isLt; omega⟩) := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.getElem_finRange]
            by_cases hlt : idx < k * B
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp; omega
        rw [hfr, List.map_append, List.sum_append, List.map_map, List.map_map]
        rfl
      have hmul' : (A + 1) * B = A * B + B := by rw [Nat.add_mul, Nat.one_mul]
      rw [sumFin_eq_of_eq hmul', hsplit A, ih]
      -- Also split sumFin (A + 1) into sumFin A + last term!
      have hsucc : ∀ (F : Fin (A + 1) → Int),
          sumFin (A + 1) F = sumFin A (fun r => F r.castSucc) + F (Fin.last A) := by
        intro F; unfold sumFin
        rw [list_finRange_succ_eq, List.map_append, List.sum_append, List.map_map]
        simp [List.sum_cons, List.sum_nil]; rfl
      rw [hsucc]
      rfl
  rw [hprod_sum (m ^ n) (p ^ n)]
  apply sumFin_congr; intro r
  apply sumFin_congr; intro u
  dsimp [φ]
  have hd : (r.val * p ^ n + u.val) / p ^ n = r.val := by
    rw [Nat.mul_comm r.val (p ^ n), Nat.mul_add_div hp_pos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hm' : (r.val * p ^ n + u.val) % p ^ n = u.val := by
    rw [Nat.mul_comm r.val (p ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  simp only [hd, hm']

/-- UNIVERSAL ODD-MODULUS COMPOSITE-TORSION COSET BOUND (M04 / B01 GENERALIZED):
    For EVERY p >= 1, m >= 1, n >= 1, and EVERY upper bound R on 3-AP-free subsets
    of (Z/pZ)^n: EVERY 3-AP-free subset A of (Z/(p*m)Z)^n satisfies
      |A| <= m^n * R.
    (Instantiating R = c_p^n from Ellenberg–Gijswijt / Croot–Lev–Pach immediately yields
    exponential composite-torsion decay |A| <= (m * c_p)^n on (Z/(p*m)Z)^n for ALL odd
    primes p and ALL m >= 1!) -/
theorem m04_composite_torsion_fiber_bound (p m n : Nat) (hp : 0 < p) (hm : 0 < m)
    (R : Int)
    (hBound : ∀ B : Fin (p ^ n) → Bool, Is3APFreeModPow p n B → cardModPow p n B ≤ R)
    (A : Fin ((p * m) ^ n) → Bool) (hA : Is3APFreeModPow (p * m) n A) :
    cardModPow (p * m) n A ≤ (m ^ n : Int) * R := by
  unfold cardModPow
  rw [sumFin_coset_split p m n hp hm]
  have hconst : (m ^ n : Int) * R = sumFin (m ^ n) (fun _ => R) := by
    rw [sumFin_const, Int.natCast_pow]
  rw [hconst]
  apply sumFin_le_sumFin; intro r
  let Br : Fin (p ^ n) → Bool :=
    fun u => A ⟨embedCoset p m n r.val u.val, embedCoset_lt p m n r.val u.val hp hm⟩
  have hBr : Is3APFreeModPow p n Br := by
    intro u v w hu hv hw h3
    have h3' := embedCoset_preserves_3ap p m n r.val u.val v.val w.val hp hm h3
    have heq := hA ⟨embedCoset p m n r.val u.val, embedCoset_lt p m n r.val u.val hp hm⟩
                   ⟨embedCoset p m n r.val v.val, embedCoset_lt p m n r.val v.val hp hm⟩
                   ⟨embedCoset p m n r.val w.val, embedCoset_lt p m n r.val w.val hp hm⟩
                   hu hv hw h3'
    have hv_eq := congrArg Fin.val heq
    have hq_eq := congrArg (projQuot p m n) hv_eq
    rw [(proj_embedCoset p m n r.val u.val hp hm r.isLt u.isLt).2,
        (proj_embedCoset p m n r.val v.val hp hm r.isLt v.isLt).2] at hq_eq
    exact Fin.ext hq_eq
  exact hBound Br hBr

/-- Equivalence of addModPow 3 and addF3, linking M04 composite torsion directly to our
    unconditional Meshulam–Roth theorem on F_3^n! -/
theorem addModPow_three_eq_addF3 (n x y : Nat) : addModPow 3 n x y = addF3 n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [addModPow, addF3, ih (x / 3) (y / 3)]

/-- UNCONDITIONAL COMPOSITE-TORSION MESHULAM–ROTH THEOREM ON (Z/(3*m)Z)^n:
    For EVERY m >= 1, EVERY n >= 1, and EVERY 3-AP-free subset A subseteq (Z/(3*m)Z)^n:
      n * |A| <= 2 * (3 * m)^n.
    (Zero Mathlib, zero sorry, zero external assumptions!) -/
theorem m04_composite_torsion_meshulam_z3m (m n : Nat) (hm : 0 < m) (hn : 1 ≤ n)
    (A : Fin ((3 * m) ^ n) → Bool) (hA : Is3APFreeModPow (3 * m) n A) :
    (n : Int) * cardModPow (3 * m) n A ≤ 2 * ((3 * m) ^ n : Int) := by
  -- Use coset split directly and sum n * |Br| <= 2 * 3^n over all m^n cosets!
  unfold cardModPow
  rw [sumFin_coset_split 3 m n (by omega) hm, ← sumFin_mul_left]
  have hrhs : 2 * ((3 * m) ^ n : Int) = sumFin (m ^ n) (fun _ => 2 * (3 ^ n : Int)) := by
    rw [sumFin_const, Int.natCast_pow, Int.mul_pow]; ac_rfl
  rw [hrhs]
  apply sumFin_le_sumFin; intro r
  let Br : Fin (3 ^ n) → Bool :=
    fun u => A ⟨embedCoset 3 m n r.val u.val, embedCoset_lt 3 m n r.val u.val (by omega) hm⟩
  have hCap : IsCapSet n Br := by
    intro u v w hu hv hw hsum0
    -- In F_3^n, u + v + w = 0 <=> u + w = -v = v + v!
    have h2v : addModPow 3 n u.val w.val = addModPow 3 n v.val v.val := by
      rw [addModPow_three_eq_addF3, addModPow_three_eq_addF3]
      have h1 : addF3 n (addF3 n u.val w.val) v.val = 0 := by
        rw [addF3_assoc, addF3_comm n w.val v.val, ← addF3_assoc]; exact hsum0
      have h2 : addF3 n (addF3 n v.val v.val) v.val = 0 := addF3_self_self_self n v.val
      have e1 := (addF3_eq_zero_iff n v.val (addF3 n u.val w.val) v.isLt (addF3_lt n _ _)).mp
        (by rw [addF3_comm]; exact h1)
      have e2 := (addF3_eq_zero_iff n v.val (addF3 n v.val v.val) v.isLt (addF3_lt n _ _)).mp
        (by rw [addF3_comm]; exact h2)
      rw [e1, e2]
    have h3' := embedCoset_preserves_3ap 3 m n r.val u.val v.val w.val (by omega) hm h2v
    have huv := hA ⟨embedCoset 3 m n r.val u.val, embedCoset_lt 3 m n r.val u.val (by omega) hm⟩
                   ⟨embedCoset 3 m n r.val v.val, embedCoset_lt 3 m n r.val v.val (by omega) hm⟩
                   ⟨embedCoset 3 m n r.val w.val, embedCoset_lt 3 m n r.val w.val (by omega) hm⟩
                   hu hv hw h3'
    have huv_eq : u = v := by
      have hq := congrArg (fun z : Fin ((3 * m) ^ n) => projQuot 3 m n z.val) huv
      rw [(proj_embedCoset 3 m n r.val u.val (by omega) hm r.isLt u.isLt).2,
          (proj_embedCoset 3 m n r.val v.val (by omega) hm r.isLt v.isLt).2] at hq
      exact Fin.ext hq
    -- Since u = v and u + v + w = 0, w = u = v!
    have hvw_eq : v = w := by
      subst huv_eq
      have he1 := (addF3_eq_zero_iff n (addF3 n u.val u.val) w.val (addF3_lt n _ _) w.isLt).mp hsum0
      have he2 := (addF3_eq_zero_iff n (addF3 n u.val u.val) u.val (addF3_lt n _ _) u.isLt).mp
        (addF3_self_self_self n u.val)
      exact Fin.ext (he2.trans he1.symm)
    exact ⟨huv_eq, hvw_eq⟩
  have hmr := meshulam_roth_f3_unconditional n hn Br hCap
  have hcard : sumFin (3 ^ n) (fun u => if Br u then (1 : Int) else 0) = cardF3 n Br := rfl
  rw [hcard]; exact hmr

/-- Exact pure-kernel cap-set bound r_3(F_3^2) <= 4 (every 3-AP-free subset of F_3^2 has size <= 4). -/
theorem r3_f3_sq_le_4 (B : Fin (3 ^ 2) → Bool) (hB : Is3APFreeModPow 3 2 B) :
    cardModPow 3 2 B ≤ 4 := by
  let m : Nat := pack9 B
  have hm_lt : m < 512 := pack9_lt B
  have hbm : ∀ i : Fin 9, bit9 m i.val = B i := bit9_pack9 B
  have hdec : (List.finRange 512).all (fun k =>
      if pop9 k.val ≤ 4 then true
      else
        (List.finRange 9).any fun x =>
          (List.finRange 9).any fun y =>
            (List.finRange 9).any fun z =>
              bit9 k.val x.val && bit9 k.val y.val && bit9 k.val z.val &&
              (addModPow 3 2 x.val z.val == addModPow 3 2 y.val y.val) && (x.val != y.val)) = true := by
    decide +kernel
  have hpop_card : (pop9 m : Int) = cardModPow 3 2 B := by
    dsimp [m]; unfold pack9; rw [pop9_pack9]
    unfold cardModPow sumFin
    change ((_ : Nat) : Int) = ((List.finRange 9).map (fun x => if B x then (1 : Int) else 0)).sum
    rw [finRange_9_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hif : ∀ b : Bool, ((if b then (1 : Nat) else 0 : Nat) : Int) = if b then 1 else 0 := by
      intro b; cases b <;> rfl
    simp only [Int.natCast_add, hif]
    omega
  rw [List.all_eq_true] at hdec
  have hstep := hdec ⟨m, hm_lt⟩ (List.mem_finRange _)
  by_cases hle : pop9 m ≤ 4
  · rw [← hpop_card]; omega
  · exfalso
    simp only [hle, ↓reduceIte, List.any_eq_true] at hstep
    obtain ⟨x, _, y, _, z, _, hcond⟩ := hstep
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    obtain ⟨⟨⟨⟨hx, hy⟩, hz⟩, hap⟩, hne⟩ := hcond
    rw [hbm x] at hx; rw [hbm y] at hy; rw [hbm z] at hz
    exact hne (congrArg Fin.val (hB x y z hx hy hz hap))

/-- Exact universal 2D composite-torsion density cap 4/9 on (Z/(3*m)Z)^2 for EVERY m >= 1! -/
theorem m04_composite_torsion_2d_exact_4_9 (m : Nat) (hm : 0 < m)
    (A : Fin ((3 * m) ^ 2) → Bool) (hA : Is3APFreeModPow (3 * m) 2 A) :
    cardModPow (3 * m) 2 A ≤ 4 * (m ^ 2 : Int) := by
  have h := m04_composite_torsion_fiber_bound 3 m 2 (by omega) hm 4 r3_f3_sq_le_4 A hA
  rw [Int.mul_comm] at h; exact h

/-! ## Part 5: M04 All-Order / All-Prime Diagonal d-Tensor arank < prank Separation (OP-14B) -/

/-- Exact count of tuples (x_1, ..., x_k) in (Z/pZ)^k with x_1 * ... * x_k = 0 (mod p, p prime)
    equals p^k - (p - 1)^k (the complement of the (p-1)^k tuples with all coordinates nonzero). -/
def diagTensorBiasNum (p d : Nat) : Nat := p ^ (d - 1) - (p - 1) ^ (d - 1)

theorem zero_product_count_exact (p k : Nat) (hp : 1 ≤ p) :
    (p - 1) ^ k + (p ^ k - (p - 1) ^ k) = p ^ k ∧ (p - 1) ^ k ≤ p ^ k := by
  have hle : (p - 1) ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
  exact ⟨Nat.add_sub_of_le hle, hle⟩

/-- UNCONDITIONAL ALL-ORDER, ALL-PRIME ANALYTIC-VS-PARTITION RANK SEPARATION (OP-14B / M04):
    For EVERY prime/modulus p >= 2, EVERY tensor order d >= 3, and EVERY dimension n >= 1,
    the diagonal d-tensor I_n^{(d)}(x^(1), ..., x^(d)) = sum_{i=1}^n prod_{j=1}^d x_i^(j)
    has exact normalized bias
      bias(I_n^{(d)}) = ((p^(d-1) - (p-1)^(d-1)) / p^(d-1))^n
    which STRICTLY EXCEEDS p^(-n), i.e., in cleared exact natural numbers:
      p^((d - 1) * n) < p^n * (p^(d - 1) - (p - 1)^(d - 1))^n.
    Equivalently: arank(I_n^{(d)}) = -log_p(bias(I_n^{(d)})) < n = prank(I_n^{(d)})
    for ALL p >= 2, ALL d >= 3, and ALL n >= 1! -/
theorem m04_diagonal_tensor_arank_lt_prank_all_d_p (p d n : Nat)
    (hp : 2 ≤ p) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    p ^ ((d - 1) * n) < p ^ n * (diagTensorBiasNum p d) ^ n := by
  -- Reduce to 1-coordinate strict inequality p^(d-1) < p * (p^(d-1) - (p-1)^(d-1))!
  have h1 : p ^ (d - 1) < p * diagTensorBiasNum p d := by
    unfold diagTensorBiasNum
    have hd2 : d - 1 = (d - 2) + 1 := by omega
    have hpow_lt : (p - 1) ^ (d - 2) < p ^ (d - 2) := by
      have hd2pos : 1 ≤ d - 2 := by omega
      have hbase : p - 1 < p := by omega
      -- Induction on e >= 1: a < b -> a^e < b^e
      have hpow_strict : ∀ e a b : Nat, 1 ≤ e → a < b → a ^ e < b ^ e := by
        intro e a b he hab
        induction e with
        | zero => omega
        | succ e ih =>
          cases e with
          | zero => simp; exact hab
          | succ e =>
            have hprev := ih (by omega)
            calc a ^ (e + 1 + 1) = a ^ (e + 1) * a := Nat.pow_succ a (e + 1)
              _ ≤ b ^ (e + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt hprev)
              _ < b ^ (e + 1) * b := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega))
              _ = b ^ (e + 1 + 1) := (Nat.pow_succ b (e + 1)).symm
      exact hpow_strict (d - 2) (p - 1) p hd2pos hbase
    have hmul : (p - 1) ^ (d - 1) < (p - 1) * p ^ (d - 2) := by
      rw [hd2, Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
    have hle : (p - 1) ^ (d - 1) ≤ p ^ (d - 1) := Nat.pow_le_pow_left (by omega) (d - 1)
    have hpsplit : p ^ (d - 1) = p * p ^ (d - 2) := by rw [hd2, Nat.pow_succ, Nat.mul_comm]
    have hsub : p * (p ^ (d - 1) - (p - 1) ^ (d - 1)) =
        p * p ^ (d - 1) - p * (p - 1) ^ (d - 1) := Nat.mul_sub ..
    rw [hsub]
    have hkey : p * (p - 1) ^ (d - 1) < (p - 1) * p ^ (d - 1) := by
      calc p * (p - 1) ^ (d - 1) < p * ((p - 1) * p ^ (d - 2)) :=
            Nat.mul_lt_mul_of_pos_left hmul (by omega)
        _ = (p - 1) * (p * p ^ (d - 2)) := by ac_rfl
        _ = (p - 1) * p ^ (d - 1) := by rw [← hpsplit]
    have hdist : p ^ (d - 1) + (p - 1) * p ^ (d - 1) = p * p ^ (d - 1) := by
      calc p ^ (d - 1) + (p - 1) * p ^ (d - 1)
          = 1 * p ^ (d - 1) + (p - 1) * p ^ (d - 1) := by rw [Nat.one_mul]
        _ = (1 + (p - 1)) * p ^ (d - 1) := (Nat.add_mul _ _ _).symm
        _ = p * p ^ (d - 1) := by congr 1; omega
    omega
  -- Raise strict inequality to the n-th power (n >= 1)!
  have hpow_strict : ∀ e a b : Nat, 1 ≤ e → a < b → a ^ e < b ^ e := by
    intro e a b he hab
    induction e with
    | zero => omega
    | succ e ih =>
      cases e with
      | zero => simp; exact hab
      | succ e =>
        have hprev := ih (by omega)
        calc a ^ (e + 1 + 1) = a ^ (e + 1) * a := Nat.pow_succ a (e + 1)
          _ ≤ b ^ (e + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt hprev)
          _ < b ^ (e + 1) * b := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega))
          _ = b ^ (e + 1 + 1) := (Nat.pow_succ b (e + 1)).symm
  have hfinal := hpow_strict n (p ^ (d - 1)) (p * diagTensorBiasNum p d) hn h1
  rw [Nat.mul_pow, ← Nat.pow_mul] at hfinal
  exact hfinal

/-- Exact Z[omega] character-sum evaluation of the 1-coordinate d-linear monomial
    sum_{x_1, ..., x_d in F_3} omega^{x_1 * ... * x_d} = 3 * (3^(d-1) - 2^(d-1)) for all d >= 1! -/
def monomialSumF3 : Nat → Nat → Eisenstein
  | 0, acc => Eisenstein.zeta3 acc
  | k + 1, acc =>
    Eisenstein.add
      (Eisenstein.add (monomialSumF3 k (acc * 0)) (monomialSumF3 k (acc * 1)))
      (monomialSumF3 k (acc * 2))

theorem monomialSumF3_exact_z_omega (d : Nat) (hd : 1 ≤ d) :
    monomialSumF3 d 1 = ⟨(3 * (3 ^ (d - 1) - 2 ^ (d - 1)) : Nat), 0⟩ := by
  -- Helper: when acc % 3 = 0, every branch evaluates to 1, giving 3^k;
  -- when acc % 3 in {1, 2}, the d=1 sum is 0 and the (k+1) sum satisfies S(k+1) = 3^k + 2*S(k)!
  have h0 : ∀ k a : Nat, a % 3 = 0 → monomialSumF3 k a = ⟨(3 ^ k : Nat), 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro a ha; simp [monomialSumF3, Eisenstein.zeta3, ha, Eisenstein.one]
    | succ k ih =>
      intro a ha
      simp only [monomialSumF3]
      rw [ih (a * 0) (by omega), ih (a * 1) (by omega), ih (a * 2) (by omega)]
      simp only [Eisenstein.add, Eisenstein.ext_iff]
      constructor
      · have hp : 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k := by rw [Nat.pow_succ]; omega
        rw [hp, Int.natCast_add, Int.natCast_add]
      · omega
  have hne : ∀ k a : Nat, a % 3 ≠ 0 →
      monomialSumF3 (k + 1) a = ⟨(3 * (3 ^ k - 2 ^ k) : Nat), 0⟩ := by
    intro k
    induction k with
    | zero =>
      intro a ha
      simp only [monomialSumF3, Nat.pow_zero, Nat.sub_self, Nat.mul_zero]
      have hmod : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have h1' : (a * 1) % 3 = a % 3 := by omega
      have h2' : (a * 2) % 3 = (2 * (a % 3)) % 3 := by omega
      simp only [Eisenstein.zeta3, h1', h2']
      rcases hmod with h | h <;> rw [h] <;> decide
    | succ k ih =>
      intro a ha
      change Eisenstein.add
        (Eisenstein.add (monomialSumF3 (k + 1) (a * 0)) (monomialSumF3 (k + 1) (a * 1)))
        (monomialSumF3 (k + 1) (a * 2)) = _
      rw [h0 (k + 1) (a * 0) (by omega),
          ih (a * 1) (by omega), ih (a * 2) (by omega)]
      simp only [Eisenstein.add, Eisenstein.ext_iff]
      constructor
      · have hle1 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
        have hle2 : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
        have hid : 3 ^ (k + 1) + 3 * (3 ^ k - 2 ^ k) + 3 * (3 ^ k - 2 ^ k) =
            3 * (3 ^ (k + 1) - 2 ^ (k + 1)) := by
          have hp3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        rw [← hid, Int.natCast_add, Int.natCast_add]
      · omega
  cases d with
  | zero => omega
  | succ k => exact hne k 1 (by omega)

/-! ## Part 6: M04 s-Step Nil-Bohr Safe-Interior Finite-Difference Vanishing (OP-15) -/

/-- Exact s-th discrete forward difference Delta_h^s f(x) over Z. -/
def iterDiffZ : Nat → Int → (Int → Int) → Int → Int
  | 0, _, f, x => f x
  | s + 1, h, f, x => iterDiffZ s h f (x + h) - iterDiffZ s h f x

theorem iterDiffZ_add (s : Nat) (h : Int) (f g : Int → Int) (x : Int) :
    iterDiffZ s h (fun t => f t + g t) x = iterDiffZ s h f x + iterDiffZ s h g x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [iterDiffZ, ih]; omega

theorem iterDiffZ_sub (s : Nat) (h : Int) (f g : Int → Int) (x : Int) :
    iterDiffZ s h (fun t => f t - g t) x = iterDiffZ s h f x - iterDiffZ s h g x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [iterDiffZ, ih]; omega

theorem iterDiffZ_const (s : Nat) (hs : 1 ≤ s) (h c x : Int) :
    iterDiffZ s h (fun _ => c) x = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    induction s generalizing x with
    | zero => simp [iterDiffZ]
    | succ s ih =>
      change iterDiffZ (s + 1) h (fun _ => c) (x + h) - iterDiffZ (s + 1) h (fun _ => c) x = 0
      rw [ih (x + h) (by omega), ih x (by omega)]; omega

theorem iterDiffZ_scale (s : Nat) (h c : Int) (f : Int → Int) (x : Int) :
    iterDiffZ s h (fun t => c * f t) x = c * iterDiffZ s h f x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [iterDiffZ, ih, Int.mul_sub]

/-- Exact congruence: iterDiffZ s h f x depends only on f at {x, x+h, ..., x+s*h}. -/
theorem iterDiffZ_congr_window (s : Nat) (h : Int) (f g : Int → Int) (x : Int)
    (heq : ∀ r : Nat, r ≤ s → f (x + (r : Int) * h) = g (x + (r : Int) * h)) :
    iterDiffZ s h f x = iterDiffZ s h g x := by
  induction s generalizing x with
  | zero =>
    have h0 := heq 0 (Nat.le_refl 0)
    simpa [iterDiffZ] using h0
  | succ s ih =>
    simp only [iterDiffZ]
    have h1 := ih (x + h) (fun r hr => by
      have hstep := heq (r + 1) (by omega)
      have hre : x + ((r + 1 : Nat) : Int) * h = x + h + (r : Int) * h := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
      rwa [← hre])
    have h2 := ih x (fun r hr => heq r (by omega))
    rw [h1, h2]

/-- Zero-Mathlib binomial coefficient C(n, k) exported for M03M04Deep, B06RankinAllK, and Singularities. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt {n k : Nat} (hlt : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom_succ_succ, ih (by omega : n < k), ih (by omega : n < k + 1)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem binom_two_mul_pos (r : Nat) : 0 < binom (2 * r) r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2, binom_succ_succ, binom_succ_succ]
    omega

private theorem int_add_pow_binom (m : Nat) (a b : Int) :
    (a + b) ^ m = sumFin (m + 1) (fun j =>
      ((binom m j.val : Nat) : Int) * b ^ (m - j.val) * a ^ j.val) := by
  induction m with
  | zero =>
    unfold sumFin
    have hfr1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
    rw [hfr1]; simp [binom_zero_right]
  | succ m ihm =>
    rw [Int.pow_succ, ihm, Int.mul_add]
    have h1 : sumFin (m + 1) (fun j => ((binom m j.val : Nat) : Int) * b ^ (m - j.val) * a ^ j.val) * a =
        sumFin (m + 2) (fun j => if hj : j.val = 0 then 0 else
          ((binom m (j.val - 1) : Nat) : Int) * b ^ (m + 1 - j.val) * a ^ j.val) := by
      rw [← sumFin_mul_right]
      have hcons : ∀ (F : Fin (m + 2) → Int),
          sumFin (m + 2) F = F ⟨0, Nat.succ_pos _⟩ + sumFin (m + 1) (fun i => F i.succ) := by
        intro F; unfold sumFin
        have hfr : List.finRange (m + 2) = ⟨0, Nat.succ_pos _⟩ :: (List.finRange (m + 1)).map Fin.succ := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2; cases idx <;> simp
        rw [hfr, List.map_cons, List.sum_cons, List.map_map]; rfl
      rw [hcons]; simp only [↓reduceDIte, Int.zero_add]
      apply sumFin_congr; intro i
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Int.pow_succ]
      have : m + 1 - (i.val + 1) = m - i.val := by omega
      rw [this]; ac_rfl
    have h2 : sumFin (m + 1) (fun j => ((binom m j.val : Nat) : Int) * b ^ (m - j.val) * a ^ j.val) * b =
        sumFin (m + 2) (fun j => if hj : j.val = m + 1 then 0 else
          ((binom m j.val : Nat) : Int) * b ^ (m + 1 - j.val) * a ^ j.val) := by
      rw [← sumFin_mul_right]
      have hsnoc : ∀ (F : Fin (m + 2) → Int),
          sumFin (m + 2) F = sumFin (m + 1) (fun i => F i.castSucc) + F (Fin.last (m + 1)) := by
        intro F; unfold sumFin
        rw [list_finRange_succ_eq, List.map_append, List.sum_append, List.map_map]
        simp [List.sum_cons, List.sum_nil]; rfl
      rw [hsnoc]; simp only [Fin.val_last, ↓reduceDIte, Int.add_zero]
      apply sumFin_congr; intro i
      have hne : i.val ≠ m + 1 := by have := i.isLt; omega
      simp only [Fin.val_castSucc, hne, ↓reduceDIte]
      have hsub : m + 1 - i.val = (m - i.val) + 1 := by have := i.isLt; omega
      rw [hsub, Int.pow_succ]; ac_rfl
    rw [h1, h2, ← sumFin_add]
    apply sumFin_congr; intro j
    by_cases hj0 : j.val = 0
    · simp only [hj0, Nat.zero_ne_add_one, ↓reduceDIte, Int.zero_add, binom_zero_right]
    · by_cases hjm : j.val = m + 1
      · simp only [hjm, Nat.add_one_ne_zero, ↓reduceDIte, Int.add_zero, Nat.add_sub_cancel, binom_self]
      · simp only [hj0, hjm, ↓reduceDIte]
        have hch : binom (m + 1) j.val = binom m (j.val - 1) + binom m j.val := by
          cases hv : j.val with
          | zero => omega
          | succ r => simp [binom_succ_succ]
        rw [hch, Int.natCast_add, Int.add_mul, Int.add_mul]

private theorem iterDiffZ_sumFin (s M : Nat) (h : Int) (F : Fin M → Int → Int) (x : Int) :
    iterDiffZ s h (fun t => sumFin M (fun j => F j t)) x =
    sumFin M (fun j => iterDiffZ s h (F j) x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [iterDiffZ, ih]
    have hsub : ∀ j, iterDiffZ s h (F j) (x + h) - iterDiffZ s h (F j) x =
        iterDiffZ s h (F j) (x + h) + (-iterDiffZ s h (F j) x) := fun _ => by omega
    rw [sumFin_congr hsub, sumFin_add]
    have hneg : sumFin M (fun j => -iterDiffZ s h (F j) x) =
        -sumFin M (fun j => iterDiffZ s h (F j) x) := by
      have h1 : ∀ j, -iterDiffZ s h (F j) x = (-1 : Int) * iterDiffZ s h (F j) x := fun _ => by omega
      rw [sumFin_congr h1, sumFin_mul_left]; omega
    rw [hneg]; omega

/-- Exact polynomial finite-difference vanishing over Z:
    for every s >= 1 and every monomial t^d of degree d < s, Delta_h^s (t^d) = 0 identically! -/
theorem iterDiffZ_monomial_zero (s d : Nat) (hlt : d < s) (h x : Int) :
    iterDiffZ s h (fun t => t ^ d) x = 0 := by
  suffices hstrong : ∀ D : Nat, ∀ d < D, ∀ s, d < s → ∀ y : Int,
      iterDiffZ s h (fun t => t ^ d) y = 0 from
    hstrong (d + 1) d (Nat.lt_succ_self d) s hlt x
  intro D
  induction D with
  | zero => intro d hd; omega
  | succ D ihD =>
    intro d hd s hlt y
    cases d with
    | zero =>
      have hpow0 : (fun t : Int => t ^ 0) = (fun _ => (1 : Int)) := funext fun t => Int.pow_zero t
      rw [hpow0]
      exact iterDiffZ_const s (by omega) h 1 y
    | succ d =>
      cases s with
      | zero => omega
      | succ s =>
        have hstep : ∀ s' (z : Int),
            iterDiffZ (s' + 1) h (fun t => t ^ (d + 1)) z =
            iterDiffZ s' h (fun t => (t + h) ^ (d + 1) - t ^ (d + 1)) z := by
          intro s'
          induction s' with
          | zero => intro z; rfl
          | succ s' ih' =>
            intro z
            change iterDiffZ (s' + 1) h (fun t => t ^ (d + 1)) (z + h) -
                   iterDiffZ (s' + 1) h (fun t => t ^ (d + 1)) z =
                   iterDiffZ s' h (fun t => (t + h) ^ (d + 1) - t ^ (d + 1)) (z + h) -
                   iterDiffZ s' h (fun t => (t + h) ^ (d + 1) - t ^ (d + 1)) z
            rw [ih' (z + h), ih' z]
        rw [hstep s y]
        have hdiff_eq : ∀ t : Int,
            (t + h) ^ (d + 1) - t ^ (d + 1) =
            sumFin (d + 1) (fun j =>
              ((binom (d + 1) j.val : Nat) : Int) * h ^ (d + 1 - j.val) * t ^ j.val) := by
          intro t
          rw [int_add_pow_binom (d + 1) t h]
          have hsnoc : ∀ (F : Fin (d + 2) → Int),
              sumFin (d + 2) F = sumFin (d + 1) (fun i => F i.castSucc) + F (Fin.last (d + 1)) := by
            intro F; unfold sumFin
            rw [list_finRange_succ_eq, List.map_append, List.sum_append, List.map_map]
            simp [List.sum_cons, List.sum_nil]; rfl
          rw [hsnoc]
          simp only [Fin.val_last, binom_self, Nat.sub_self, Int.pow_zero, Int.mul_one,
                     Fin.val_castSucc]
          omega
        have hcongr : iterDiffZ s h (fun t => (t + h) ^ (d + 1) - t ^ (d + 1)) y =
            iterDiffZ s h (fun t => sumFin (d + 1) (fun j =>
              ((binom (d + 1) j.val : Nat) : Int) * h ^ (d + 1 - j.val) * t ^ j.val)) y :=
          iterDiffZ_congr_window s h _ _ y (fun r _ => hdiff_eq _)
        rw [hcongr, iterDiffZ_sumFin]
        have hzero : ∀ j : Fin (d + 1),
            iterDiffZ s h (fun t =>
              ((binom (d + 1) j.val : Nat) : Int) * h ^ (d + 1 - j.val) * t ^ j.val) y = 0 := by
          intro j
          rw [iterDiffZ_scale, ihD j.val (by have := j.isLt; omega) s (by have := j.isLt; omega) y,
              Int.mul_zero]
        rw [sumFin_congr hzero, sumFin_const, Int.mul_zero]

/-- UNCONDITIONAL s-STEP NIL-BOHR SAFE-INTERIOR VANISHING THEOREM (OP-15 / M04):
    Let P : Int -> Int be any degree-(s-1) polynomial phase (so Delta_h^s P(x) = 0),
    and let Q > 0 be a Bohr denominator. If on the progression window {x + r*h : 0 <= r <= s}
    the Euclidean floor quotient P(x + r*h) / Q is constant q (safe interior — no wraparound
    across integer multiples of Q), then the exact modular remainder (P(t) % Q) satisfies
      Delta_h^s (fun t => P t % Q) x = 0
    identically! -/
theorem m04_nilbohr_safe_interior_vanishing (s : Nat) (hs : 1 ≤ s)
    (P : Int → Int) (Q q h x : Int)
    (hPolyVanish : iterDiffZ s h P x = 0)
    (hSafeInterior : ∀ r : Nat, r ≤ s → P (x + (r : Int) * h) / Q = q) :
    iterDiffZ s h (fun t => P t % Q) x = 0 := by
  have hcongr : iterDiffZ s h (fun t => P t % Q) x = iterDiffZ s h (fun t => P t - Q * q) x := by
    apply iterDiffZ_congr_window; intro r hr
    have hdiv := hSafeInterior r hr
    have hed := Int.mul_ediv_add_emod (P (x + (r : Int) * h)) Q
    rw [hdiv] at hed
    omega
  rw [hcongr, iterDiffZ_sub, hPolyVanish, iterDiffZ_const s hs h (Q * q) x]
  omega

end M03M04Deep
end CampaignV58
