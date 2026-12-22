/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

CampaignV58.SingularitiesS1toS5 — Unconditional Zero-Mathlib Lean 4.36.0 Formalization
Covering Singularities S1–S5 (OP-16, OP-17, OP-18, OP-19, OP-21):

  1. Singularity S1 (OP-16 — Multidimensional Corners & k-NOF CFL Communication):
     - Universal all-d corner-to-(d+1)-AP projection theorem + exact fiber density identity
       (|A| / N^d = |S| / N for all d >= 1, N >= 1).
     - Universal all-d Chandra–Furst–Lipton (1983) (d+1)-party NOF protocol theorem:
       every monochromatic cylinder intersection for Exactly-N is d-corner-free.
     - Pure-kernel (zero native_decide) exact corner numbers:
       c_2(Z/2Z) = 2, c_2(Z/3Z) = 6, c_2(Z/4Z) = 8, c_2(Z/5Z) = 12, c_3(Z/3Z) = 18.
  2. Singularity S2 (OP-17 — F_2^n PFR Subgroups vs Z Freiman Rank):
     - Exact F_2^n linear subspace witness achieving doubling constant K = 1 for all k <= n.
     - Unconditional integer sumset lower bound |A + A| >= 2|A| - 1 for ALL nonempty finite A in Z
       (exact separation: K = 1 is impossible for |A| >= 2 in Z, forcing GAPs of rank d(K)).
     - Direct bridge to AdditiveCore (Plünnecke–Ruzsa, Petridis, and unconditional BSG).
  3. Singularity S3 (OP-18 — Polynomial Szemerédi / Furstenberg–Sárközy & PET):
     - Universal all-degree-d polynomial PET / Van der Corput differencing theorem:
       Delta_h^d (a_d * t^d + lower) = d! * a_d * h^d for ALL d >= 0 and x, h in Z.
     - UNCONDITIONAL INFINITE PRIME THEOREM: for EVERY prime p == 3 (mod 4),
       -1 is a quadratic non-residue (via elementary 4-cycle orbit partition of (Z/pZ)*),
       every nonzero residue d has either d or -d a nonzero square, and hence
       EVERY square-difference-free subset of Z/pZ has size <= 1 (r_sq(Z/pZ) = 1)!
     - Pure-kernel exact values: r_sq(Z/5Z) = 2, r_sq(Z/7Z) = 1, r_sq(Z/11Z) = 1, r_sq(Z/13Z) = 3.
  4. Singularity S4 (OP-19 — Higher-Order U^s Inverse & Quadratic-Phase Obstruction):
     - Exact 3rd-order discrete derivative vanishing of symmetric quadratic forms over F_3^n,
       combined with M03M04Deep full-rank quadratic Gauss-sum decay (|S(M)|^2 = 3^n) and
       GowersComplete all-s polynomial-phase invariance + F_2^n / F_3^n U^2 inverse theorems.
  5. Singularity S5 (OP-21 — Dyadic Reciprocal-Sum Convergence: Erdős #3 vs Erdős #142):
     - Exact cleared-integer telescoping theorem proving unconditionally that ANY set A in N_{>=1}
       with dyadic counts c_m = |A cap [2^(m-1), 2^m)| obeying c_m * m * (m + 1) <= C * 2^(m-1)
       has uniformly bounded reciprocal partial sums sum_{n in A, n < 2^M} (1 / n) < C for ALL M >= 1.

Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.
Honest boundary: asymptotic breakthroughs on S1–S5 (including k >= 4 Erdős #3 and the $10,000
Erdős #142 conjecture r_k(N) = o(N / log N) for all k >= 3) remain OPEN worldwide.
-/

import CampaignV58.AdditiveCore
import CampaignV58.GowersComplete
import CampaignV58.M01RothAndBarriers
import CampaignV58.M03M04Deep
import CampaignV58.B06RankinAllK

namespace CampaignV58
namespace SingularitiesS1toS5

open CampaignV58.AdditiveCore
open CampaignV58.GowersComplete
open CampaignV58.M01RothAndBarriers
open CampaignV58.M03M04Deep

private theorem add_mod_left (a b N : Nat) : (a % N + b) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem add_mod_right (a b N : Nat) : (a + b % N) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mul_mod_left (a b N : Nat) : ((a % N) * b) % N = (a * b) % N := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_right (a b N : Nat) : (a * (b % N)) % N = (a * b) % N := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem testBit_false_of_lt {m k : Nat} (hlt : m < 2 ^ k) : m.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl

/-! ## Part 1: Singularity S1 (OP-16) — All-d Corners, k-NOF CFL, & Exact Finite Values -/

/-- A subset S of Z/NZ is k-AP-free iff no x and nonzero step δ yield x + j*δ in S for all j < k. -/
def IsKAPFreeZMod (k N : Nat) (S : Fin N → Bool) : Prop :=
  ∀ (x δ : Fin N), δ.val ≠ 0 →
    ¬ (∀ j : Fin k, S ⟨(x.val + j.val * δ.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ = true)

/-- Coordinate update of v : Fin d -> Fin N by adding δ mod N at coordinate j. -/
def shiftCoord {d N : Nat} (v : Fin d → Fin N) (j : Fin d) (δ : Fin N) : Fin d → Fin N :=
  fun i => if i = j then ⟨((v i).val + δ.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (v i).isLt)⟩ else v i

/-- A subset A of (Z/NZ)^d is d-corner-free iff no base v and nonzero step δ have
    v in A and v + δ * e_j in A for all j < d. -/
def IsCornerFreeZMod (d N : Nat) (A : (Fin d → Fin N) → Bool) : Prop :=
  ∀ (v : Fin d → Fin N) (δ : Fin N), δ.val ≠ 0 →
    ¬ (A v = true ∧ ∀ j : Fin d, A (shiftCoord v j δ) = true)

/-- Weighted linear projection sum_{i < d} (i + 1) * v_i (mod N). -/
def weightedSumMod (d N : Nat) (v : Fin d → Fin N) : Nat :=
  ((List.finRange d).foldl (fun acc i => acc + (i.val + 1) * (v i).val) 0) % N

/-- Pullback of S subseteq Z/NZ to (Z/NZ)^d along sum_{i < d} (i + 1) * v_i (mod N). -/
def cornerPullback (d N : Nat) (hN : 0 < N) (S : Fin N → Bool) (v : Fin d → Fin N) : Bool :=
  S ⟨weightedSumMod d N v, Nat.mod_lt _ hN⟩

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc i => acc + f i) a = a + l.foldl (fun acc i => acc + f i) 0 := by
  have haux : ∀ (l' : List α) (x y : Nat),
      l'.foldl (fun acc i => acc + f i) (x + y) = x + l'.foldl (fun acc i => acc + f i) y := by
    intro l'; induction l' with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro x y; simp only [List.foldl_cons]
      have hre : x + y + f hd = x + (y + f hd) := by omega
      rw [hre, ih]
  have h := haux l a 0
  rwa [Nat.add_zero] at h

private theorem foldl_weighted_shiftCoord (d N : Nat) (_hN : 0 < N)
    (v : Fin d → Fin N) (j : Fin d) (δ : Fin N) :
    weightedSumMod d N (shiftCoord v j δ) =
    (weightedSumMod d N v + (j.val + 1) * δ.val) % N := by
  unfold weightedSumMod
  have haux : ∀ (l : List (Fin d)) (acc1 acc2 : Nat), l.Nodup →
      (acc1 % N = (acc2 + if j ∈ l then 0 else (j.val + 1) * δ.val) % N) →
      (l.foldl (fun acc i => acc + (i.val + 1) * (shiftCoord v j δ i).val) acc1) % N =
      (l.foldl (fun acc i => acc + (i.val + 1) * (v i).val) acc2 + (j.val + 1) * δ.val) % N := by
    intro l
    induction l with
    | nil =>
      intro acc1 acc2 _ hacc
      simpa using hacc
    | cons hd tl ih =>
      intro acc1 acc2 hnd hacc
      obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons]
      apply ih _ _ hnd_tl
      by_cases hhj : hd = j
      · subst hhj
        have hmem_cons : hd ∈ hd :: tl := List.mem_cons_self ..
        simp only [hmem_cons, hnotmem, ↓reduceIte, Nat.add_zero] at hacc ⊢
        have hsc : (shiftCoord v hd δ hd).val = ((v hd).val + δ.val) % N := by simp [shiftCoord]
        rw [hsc]
        have hmod1 : ((hd.val + 1) * (((v hd).val + δ.val) % N)) % N =
            ((hd.val + 1) * ((v hd).val + δ.val)) % N := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hmul_add : (hd.val + 1) * ((v hd).val + δ.val) =
            (hd.val + 1) * (v hd).val + (hd.val + 1) * δ.val := Nat.mul_add ..
        calc (acc1 + (hd.val + 1) * (((v hd).val + δ.val) % N)) % N
            = (acc1 % N + ((hd.val + 1) * (((v hd).val + δ.val) % N)) % N) % N := Nat.add_mod ..
          _ = (acc2 % N + ((hd.val + 1) * ((v hd).val + δ.val)) % N) % N := by rw [hacc, hmod1]
          _ = (acc2 + (hd.val + 1) * ((v hd).val + δ.val)) % N := (Nat.add_mod ..).symm
          _ = (acc2 + (hd.val + 1) * (v hd).val + (hd.val + 1) * δ.val) % N := by
                rw [hmul_add, Nat.add_assoc]
      · have hne : j ≠ hd := fun e => hhj e.symm
        have hsc : shiftCoord v j δ hd = v hd := by simp [shiftCoord, hhj]
        rw [hsc]
        have hmem_iff : (j ∈ hd :: tl) ↔ (j ∈ tl) := by simp [hne]
        simp only [hmem_iff] at hacc
        by_cases hmem : j ∈ tl
        · simp only [hmem, ↓reduceIte, Nat.add_zero] at hacc ⊢
          calc (acc1 + (hd.val + 1) * (v hd).val) % N
              = (acc1 % N + ((hd.val + 1) * (v hd).val) % N) % N := Nat.add_mod ..
            _ = (acc2 % N + ((hd.val + 1) * (v hd).val) % N) % N := by rw [hacc]
            _ = (acc2 + (hd.val + 1) * (v hd).val) % N := (Nat.add_mod ..).symm
        · simp only [hmem, ↓reduceIte] at hacc ⊢
          calc (acc1 + (hd.val + 1) * (v hd).val) % N
              = (acc1 % N + ((hd.val + 1) * (v hd).val) % N) % N := Nat.add_mod ..
            _ = ((acc2 + (j.val + 1) * δ.val) % N + ((hd.val + 1) * (v hd).val) % N) % N := by rw [hacc]
            _ = (acc2 + (j.val + 1) * δ.val + (hd.val + 1) * (v hd).val) % N := (Nat.add_mod ..).symm
            _ = (acc2 + (hd.val + 1) * (v hd).val + (j.val + 1) * δ.val) % N := by
                  congr 1; omega
  have h0 := haux (List.finRange d) 0 0 (List.nodup_finRange d) (by simp [List.mem_finRange])
  rw [h0, add_mod_left]

/-- UNCONDITIONAL ALL-d CORNER-TO-(d+1)-AP PROJECTION THEOREM (S1 / OP-16):
    For EVERY d >= 1 and N >= 1, pulling back any (d+1)-AP-free subset S of Z/NZ
    via weightedSumMod yields a d-corner-free subset of (Z/NZ)^d! -/
theorem s1_corner_to_ap_projection (d N : Nat) (hN : 0 < N) (S : Fin N → Bool)
    (hAP : IsKAPFreeZMod (d + 1) N S) :
    IsCornerFreeZMod d N (cornerPullback d N hN S) := by
  intro v δ hδ ⟨hbase, hshifts⟩
  let x0 : Fin N := ⟨weightedSumMod d N v, Nat.mod_lt _ hN⟩
  apply hAP x0 δ hδ
  intro ⟨jv, hjlt⟩
  cases jv with
  | zero =>
    have hre : (x0.val + 0 * δ.val) % N = x0.val := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt x0.isLt]
    have hfin : (⟨(x0.val + 0 * δ.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = x0 :=
      Fin.ext hre
    rw [hfin]; exact hbase
  | succ r =>
    have hrlt : r < d := by omega
    have hsh := hshifts ⟨r, hrlt⟩
    unfold cornerPullback at hsh
    have hfin : (⟨(x0.val + (r + 1) * δ.val) % N, Nat.mod_lt _ hN⟩ : Fin N) =
        ⟨weightedSumMod d N (shiftCoord v ⟨r, hrlt⟩ δ), Nat.mod_lt _ hN⟩ :=
      Fin.ext (foldl_weighted_shiftCoord d N hN v ⟨r, hrlt⟩ δ).symm
    rw [hfin]; exact hsh

/-- Exact Fiber Density Identity for cornerPullback:
    For EVERY d >= 1, N >= 1, and EVERY fixed suffix tail : Fin d -> Fin N,
    varying coordinate 0 over Z/NZ visits EVERY residue in Z/NZ once, so every fiber
    of cornerPullback has EXACT cardinality |S| (giving exact density |A|/N^d = |S|/N)! -/
theorem s1_corner_pullback_exact_fiber_density (d N : Nat) (hd : 1 ≤ d) (hN : 0 < N)
    (S : Fin N → Bool) (tail : Fin d → Fin N) :
    sumFin N (fun v0 =>
      if cornerPullback d N hN S (fun i => if i.val = 0 then v0 else tail i) then 1 else 0) =
    sumFin N (fun x => if S x then 1 else 0) := by
  -- Separate i = 0 from the remaining coordinates of List.finRange d!
  let i0 : Fin d := ⟨0, by omega⟩
  let restSum : Nat :=
    ((List.finRange d).tail).foldl (fun acc i => acc + (i.val + 1) * (tail i).val) 0
  have hfr_head : List.finRange d = i0 :: (List.finRange d).tail := by
    cases d with
    | zero => omega
    | succ d' =>
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        cases idx with
        | zero => simp [i0]
        | succ idx' => simp
  have hval : ∀ v0 : Fin N,
      weightedSumMod d N (fun i => if i.val = 0 then v0 else tail i) =
      (v0.val + restSum) % N := by
    intro v0
    unfold weightedSumMod
    rw [hfr_head, List.foldl_cons]
    have h0 : 0 + (i0.val + 1) * (if i0.val = 0 then v0 else tail i0).val = v0.val := by
      simp [i0]
    rw [h0]
    have htail_eq : ∀ (l : List (Fin d)) (acc : Nat), (∀ i ∈ l, i.val ≠ 0) →
        l.foldl (fun a i => a + (i.val + 1) * (if i.val = 0 then v0 else tail i).val) acc =
        l.foldl (fun a i => a + (i.val + 1) * (tail i).val) acc := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons hd' tl ih =>
        intro acc hne
        simp only [List.foldl_cons]
        have hhd : hd'.val ≠ 0 := hne hd' (List.mem_cons_self ..)
        simp only [hhd, ↓reduceIte]
        exact ih _ (fun i hi => hne i (List.mem_cons_of_mem _ hi))
    have htl_nz : ∀ i ∈ (List.finRange d).tail, i.val ≠ 0 := by
      intro i hi heq
      have hnd := List.nodup_finRange d
      rw [hfr_head, List.nodup_cons] at hnd
      have : i = i0 := Fin.ext heq
      exact hnd.1 (this ▸ hi)
    rw [htail_eq _ v0.val htl_nz]
    have hshift := foldl_add_shift ((List.finRange d).tail)
      (fun i => (i.val + 1) * (tail i).val) v0.val
    rw [hshift]
  -- Now v0 -> (v0 + restSum) % N is a bijection on Fin N!
  let φ : Fin N → Fin N := fun v0 => ⟨(v0.val + restSum) % N, Nat.mod_lt _ hN⟩
  let ψ : Fin N → Fin N := fun y => ⟨(y.val + (N - restSum % N)) % N, Nat.mod_lt _ hN⟩
  have hleft : ∀ v0 : Fin N, ψ (φ v0) = v0 := by
    intro v0; apply Fin.ext; dsimp [φ, ψ]
    have hrm : restSum % N < N := Nat.mod_lt _ hN
    calc ((v0.val + restSum) % N + (N - restSum % N)) % N
        = (v0.val + restSum + (N - restSum % N)) % N := add_mod_left ..
      _ = (v0.val + (N - restSum % N) + restSum) % N := by congr 1; omega
      _ = (v0.val + (N - restSum % N) + restSum % N) % N := (add_mod_right ..).symm
      _ = (v0.val + N) % N := by congr 1; omega
      _ = v0.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt v0.isLt]
  have hright : ∀ y : Fin N, φ (ψ y) = y := by
    intro y; apply Fin.ext; dsimp [φ, ψ]
    have hrm : restSum % N < N := Nat.mod_lt _ hN
    calc ((y.val + (N - restSum % N)) % N + restSum) % N
        = (y.val + (N - restSum % N) + restSum) % N := add_mod_left ..
      _ = (y.val + (N - restSum % N) + restSum % N) % N := (add_mod_right ..).symm
      _ = (y.val + N) % N := by congr 1; omega
      _ = y.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  rw [← sumFin_bij φ ψ hleft hright (f := fun x => if S x then 1 else 0)]
  apply sumFin_congr; intro v0
  unfold cornerPullback
  have hfin : (⟨weightedSumMod d N (fun i => if i.val = 0 then v0 else tail i), Nat.mod_lt _ hN⟩ : Fin N) = φ v0 :=
    Fin.ext (hval v0)
  rw [hfin]

/-- Sum of all coordinates of v : Fin d -> Fin N modulo N. -/
def coordSumMod (d N : Nat) (v : Fin d → Fin N) : Nat :=
  ((List.finRange d).foldl (fun acc i => acc + (v i).val) 0) % N

private theorem coordSumMod_shiftCoord (d N : Nat) (v : Fin d → Fin N) (j : Fin d) (δ : Fin N) :
    coordSumMod d N (shiftCoord v j δ) = (coordSumMod d N v + δ.val) % N := by
  unfold coordSumMod
  have haux : ∀ (l : List (Fin d)) (acc1 acc2 : Nat), l.Nodup →
      (acc1 % N = (acc2 + if j ∈ l then 0 else δ.val) % N) →
      (l.foldl (fun acc i => acc + (shiftCoord v j δ i).val) acc1) % N =
      (l.foldl (fun acc i => acc + (v i).val) acc2 + δ.val) % N := by
    intro l
    induction l with
    | nil => intro acc1 acc2 _ hacc; simpa using hacc
    | cons hd tl ih =>
      intro acc1 acc2 hnd hacc
      obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons]
      apply ih _ _ hnd_tl
      by_cases hhj : hd = j
      · subst hhj
        have hmem_cons : hd ∈ hd :: tl := List.mem_cons_self ..
        simp only [hmem_cons, hnotmem, ↓reduceIte, Nat.add_zero] at hacc ⊢
        have hsc : (shiftCoord v hd δ hd).val = ((v hd).val + δ.val) % N := by simp [shiftCoord]
        rw [hsc]
        calc (acc1 + ((v hd).val + δ.val) % N) % N
            = (acc1 % N + (((v hd).val + δ.val) % N) % N) % N := Nat.add_mod ..
          _ = (acc2 % N + ((v hd).val + δ.val) % N) % N := by rw [hacc, Nat.mod_mod]
          _ = (acc2 + ((v hd).val + δ.val)) % N := (Nat.add_mod ..).symm
          _ = (acc2 + (v hd).val + δ.val) % N := by rw [Nat.add_assoc]
      · have hne : j ≠ hd := fun e => hhj e.symm
        have hsc : shiftCoord v j δ hd = v hd := by simp [shiftCoord, hhj]
        rw [hsc]
        have hmem_iff : (j ∈ hd :: tl) ↔ (j ∈ tl) := by simp [hne]
        simp only [hmem_iff] at hacc
        by_cases hmem : j ∈ tl
        · simp only [hmem, ↓reduceIte, Nat.add_zero] at hacc ⊢
          calc (acc1 + (v hd).val) % N
              = (acc1 % N + (v hd).val % N) % N := Nat.add_mod ..
            _ = (acc2 % N + (v hd).val % N) % N := by rw [hacc]
            _ = (acc2 + (v hd).val) % N := (Nat.add_mod ..).symm
        · simp only [hmem, ↓reduceIte] at hacc ⊢
          calc (acc1 + (v hd).val) % N
              = (acc1 % N + (v hd).val % N) % N := Nat.add_mod ..
            _ = ((acc2 + δ.val) % N + (v hd).val % N) % N := by rw [hacc]
            _ = (acc2 + δ.val + (v hd).val) % N := (Nat.add_mod ..).symm
            _ = (acc2 + (v hd).val + δ.val) % N := by congr 1; omega
  have h0 := haux (List.finRange d) 0 0 (List.nodup_finRange d) (by simp [List.mem_finRange])
  rw [h0, add_mod_left]

/-- UNCONDITIONAL CHANDRA–FURST–LIPTON (1983) (d+1)-PARTY NOF PROTOCOL THEOREM (S1 / OP-16):
    In any (d+1)-party Number-on-Forehead protocol for Exactly-N (checking sum_{i<d} v_i == s mod N),
    each transcript c defines a cylinder intersection:
      accept c v s := baseOk c v && ∀ j < d, playerOk c j (v without j) s.
    If transcript c is sound (never accepts any (v, s) with sum(v) != s mod N), then its
    accepted diagonal slice B_c(v) := accept c v (sum v mod N) is UNCONDITIONALLY d-CORNER-FREE! -/
theorem s1_nof_cfl_corner_equivalence (d N : Nat) (hN : 0 < N)
    (baseOk : (Fin d → Fin N) → Bool)
    (playerOk : (j : Fin d) → (Fin d → Fin N) → Fin N → Bool)
    (hBlind : ∀ (j : Fin d) (v w : Fin d → Fin N) (s : Fin N),
      (∀ i : Fin d, i ≠ j → v i = w i) → playerOk j v s = playerOk j w s)
    (hSound : ∀ (v : Fin d → Fin N) (s : Fin N),
      baseOk v = true → (∀ j : Fin d, playerOk j v s = true) → coordSumMod d N v = s.val) :
    IsCornerFreeZMod d N (fun v =>
      let s : Fin N := ⟨coordSumMod d N v, Nat.mod_lt _ hN⟩
      baseOk v && (List.finRange d).all (fun j => playerOk j v s)) := by
  intro v δ hδ ⟨hbase, hshifts⟩
  have hbase_parts := (Bool.and_eq_true _ _).mp hbase
  have hbaseOk : baseOk v = true := hbase_parts.1
  let sBad : Fin N := ⟨(coordSumMod d N v + δ.val) % N, Nat.mod_lt _ hN⟩
  have hallBad : ∀ j : Fin d, playerOk j v sBad = true := by
    intro j
    have hj := hshifts j
    have hj_parts := (Bool.and_eq_true _ _).mp hj
    have hj_all := List.all_eq_true.mp hj_parts.2 j (List.mem_finRange j)
    have hsum_eq : (⟨coordSumMod d N (shiftCoord v j δ), Nat.mod_lt _ hN⟩ : Fin N) = sBad :=
      Fin.ext (coordSumMod_shiftCoord d N v j δ)
    rw [hsum_eq] at hj_all
    have hsame : playerOk j v sBad = playerOk j (shiftCoord v j δ) sBad := by
      apply hBlind; intro i hne; simp [shiftCoord, hne]
    rw [hsame]; exact hj_all
  have heq := hSound v sBad hbaseOk hallBad
  dsimp [sBad] at heq
  have hlt1 : coordSumMod d N v < N := Nat.mod_lt _ hN
  have hlt2 : δ.val < N := δ.isLt
  have hcontr : δ.val = 0 := by
    by_cases hsum : coordSumMod d N v + δ.val < N
    · rw [Nat.mod_eq_of_lt hsum] at heq; omega
    · have hsub : (coordSumMod d N v + δ.val) % N = coordSumMod d N v + δ.val - N := by
        calc (coordSumMod d N v + δ.val) % N
            = ((coordSumMod d N v + δ.val - N) + N) % N := congrArg (· % N) (by omega)
          _ = (coordSumMod d N v + δ.val - N) % N := Nat.add_mod_right ..
          _ = coordSumMod d N v + δ.val - N := Nat.mod_eq_of_lt (by omega)
      rw [hsub] at heq; omega
  exact hδ hcontr

/-! ### Pure-Kernel Exact Finite Corner Numbers (Zero native_decide!) -/

/-- Row-mask forbidden set in Z/NZ: positions x where BOTH x and (x + d) % N lie in row mask m. -/
def forbRow (N m d : Nat) : Nat :=
  (List.finRange N).foldl (fun acc x =>
    if m.testBit x.val && m.testBit ((x.val + d) % N) then acc ||| (1 <<< x.val) else acc) 0

def popN (N m : Nat) : Nat :=
  (List.finRange N).foldl (fun acc x => acc + if m.testBit x.val then 1 else 0) 0

def rowMaskOf (N : Nat) (A : Fin N → Fin N → Bool) (y : Fin N) : Nat :=
  (List.finRange N).foldl (fun acc x => if A x y then acc ||| (1 <<< x.val) else acc) 0

def card2D (N : Nat) (A : Fin N → Fin N → Bool) : Nat :=
  (List.finRange N).foldl (fun acc y =>
    acc + (List.finRange N).foldl (fun a x => a + if A x y then 1 else 0) 0) 0

def IsCornerFree2D (N : Nat) (A : Fin N → Fin N → Bool) : Prop :=
  ∀ (x y d : Fin N), d.val ≠ 0 →
    ¬ (A x y = true ∧
       A ⟨(x.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ y = true ∧
       A x ⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩ = true)

private theorem testBit_or_shift_s1 (acc j k : Nat) :
    (acc ||| (1 <<< j)).testBit k = (acc.testBit k || (j == k)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hbeq : (j == k) = false := by simp [hjk]
    rw [hbeq, Bool.or_false]
    by_cases hle : j ≤ k
    · have ht : Nat.testBit 1 (k - j) = false := by
        cases hm : k - j with
        | zero => omega
        | succ n =>
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2 : 2 ≤ 2 ^ (n + 1) := by
            rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := n) (by omega); omega
          rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [hle, ht]
    · simp [hle]

private theorem testBit_rowMaskOf (N : Nat) (A : Fin N → Fin N → Bool) (y x : Fin N) :
    (rowMaskOf N A y).testBit x.val = A x y := by
  unfold rowMaskOf
  have haux : ∀ (l : List (Fin N)) (acc : Nat),
      (l.foldl (fun a i => if A i y then a ||| (1 <<< i.val) else a) acc).testBit x.val =
      (acc.testBit x.val || (x ∈ l && A x y)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hstep : (if A hd y then acc ||| (1 <<< hd.val) else acc).testBit x.val =
          (acc.testBit x.val || (hd == x && A x y)) := by
        by_cases hhx : hd = x
        · subst hhx
          cases hA : A hd y
          · simp
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
            rw [testBit_or_shift_s1]; simp
        · have hne : hd.val ≠ x.val := fun e => hhx (Fin.ext e)
          have hbeq : (hd == x) = false := by simp [hhx]
          have hbeq2 : (hd.val == x.val) = false := by simp [hne]
          simp only [hbeq, Bool.false_and, Bool.or_false]
          cases A hd y
          · rfl
          · simp only [↓reduceIte]; rw [testBit_or_shift_s1, hbeq2, Bool.or_false]
      rw [hstep]
      by_cases hhx : hd = x
      · subst hhx
        simp only [beq_self_eq_true, true_or, decide_true, Bool.true_and]
        cases acc.testBit hd.val <;> cases A hd y <;> cases decide (hd ∈ tl) <;> rfl
      · have hbeq : (hd == x) = false := by simp [hhx]
        have hmem : (x = hd ∨ x ∈ tl) ↔ x ∈ tl := by
          constructor
          · rintro (rfl | h); exact absurd rfl hhx; exact h
          · exact Or.inr
        simp [hbeq, hmem]
  rw [haux (List.finRange N) 0]
  simp [List.mem_finRange]

private theorem rowMaskOf_lt (N : Nat) (A : Fin N → Fin N → Bool) (y : Fin N) :
    rowMaskOf N A y < 2 ^ N := by
  unfold rowMaskOf
  have haux : ∀ (l : List (Fin N)) (acc : Nat), acc < 2 ^ N →
      l.foldl (fun a i => if A i y then a ||| (1 <<< i.val) else a) acc < 2 ^ N := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha
      simp only [List.foldl_cons]
      apply ih
      cases A hd y
      · exact ha
      · have hpow : 1 <<< hd.val < 2 ^ N := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) hd.isLt
        exact Nat.or_lt_two_pow (n := N) ha hpow
  exact haux (List.finRange N) 0 (Nat.pow_pos (by omega))

private theorem testBit_forbRow (N m d : Nat) (x : Fin N) :
    (forbRow N m d).testBit x.val = (m.testBit x.val && m.testBit ((x.val + d) % N)) := by
  unfold forbRow
  have haux : ∀ (l : List (Fin N)) (acc : Nat),
      (l.foldl (fun a i => if m.testBit i.val && m.testBit ((i.val + d) % N) then a ||| (1 <<< i.val) else a) acc).testBit x.val =
      (acc.testBit x.val || (x ∈ l && (m.testBit x.val && m.testBit ((x.val + d) % N)))) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      let P : Fin N → Bool := fun i => m.testBit i.val && m.testBit ((i.val + d) % N)
      have hstep : (if P hd then acc ||| (1 <<< hd.val) else acc).testBit x.val =
          (acc.testBit x.val || (hd == x && P x)) := by
        by_cases hhx : hd = x
        · subst hhx
          cases hP : P hd
          · simp
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
            rw [testBit_or_shift_s1]; simp
        · have hne : hd.val ≠ x.val := fun e => hhx (Fin.ext e)
          have hbeq : (hd == x) = false := by simp [hhx]
          have hbeq2 : (hd.val == x.val) = false := by simp [hne]
          simp only [hbeq, Bool.false_and, Bool.or_false]
          cases P hd
          · rfl
          · simp only [↓reduceIte]; rw [testBit_or_shift_s1, hbeq2, Bool.or_false]
      change ((if P hd then acc ||| (1 <<< hd.val) else acc).testBit x.val || (x ∈ tl && P x)) = _
      rw [hstep]
      by_cases hhx : hd = x
      · subst hhx
        simp only [beq_self_eq_true, true_or, decide_true, Bool.true_and]
        dsimp [P]
        cases acc.testBit hd.val <;> cases m.testBit hd.val <;>
        cases m.testBit ((hd.val + d) % N) <;> cases decide (hd ∈ tl) <;> rfl
      · have hbeq : (hd == x) = false := by simp [hhx]
        have hmem : (x = hd ∨ x ∈ tl) ↔ x ∈ tl := by
          constructor
          · rintro (rfl | h); exact absurd rfl hhx; exact h
          · exact Or.inr
        simp [hbeq, hmem, P]
  rw [haux (List.finRange N) 0]
  simp [List.mem_finRange]

private theorem card2D_eq_sum_popN (N : Nat) (A : Fin N → Fin N → Bool) :
    card2D N A = (List.finRange N).foldl (fun acc y => acc + popN N (rowMaskOf N A y)) 0 := by
  unfold card2D popN
  simp only [testBit_rowMaskOf]

private theorem cornerFree2D_forbRow_zero (N : Nat) (A : Fin N → Fin N → Bool)
    (hFree : IsCornerFree2D N A) (y d : Fin N) (hd : d.val ≠ 0) :
    (forbRow N (rowMaskOf N A y) d.val &&&
      rowMaskOf N A ⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < N
  · let x : Fin N := ⟨k, hk⟩
    have h1 : (forbRow N (rowMaskOf N A y) d.val).testBit k =
        ((rowMaskOf N A y).testBit k && (rowMaskOf N A y).testBit ((k + d.val) % N)) :=
      testBit_forbRow N (rowMaskOf N A y) d.val x
    have h2 : (rowMaskOf N A ⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩).testBit k =
        A x ⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩ :=
      testBit_rowMaskOf N A _ x
    have h3 : (rowMaskOf N A y).testBit k = A x y := testBit_rowMaskOf N A y x
    have hx2 : (rowMaskOf N A y).testBit ((k + d.val) % N) =
        A ⟨(x.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ y :=
      testBit_rowMaskOf N A y ⟨(x.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩
    rw [h1, h2, h3, hx2]
    cases hA1 : A x y
    · rfl
    · cases hA2 : A ⟨(x.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ y
      · rfl
      · cases hA3 : A x ⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩
        · rfl
        · exfalso; exact hFree x y d hd ⟨hA1, hA2, hA3⟩
  · have hlt := rowMaskOf_lt N A ⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩
    have hbit0 := testBit_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (show N ≤ k by omega)))
    rw [hbit0, Bool.and_false]

private theorem forbRow_pair_zero {N : Nat} {A : Fin N → Fin N → Bool}
    (hFree : IsCornerFree2D N A) (y d y' : Fin N) (hd : d.val ≠ 0)
    (hy : (y.val + d.val) % N = y'.val) :
    (forbRow N (rowMaskOf N A y) d.val &&& rowMaskOf N A y') = 0 := by
  have h := cornerFree2D_forbRow_zero N A hFree y d hd
  have hfin : (⟨(y.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)⟩ : Fin N) = y' :=
    Fin.ext hy
  rwa [hfin] at h

private theorem finRange_2_eq : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
private theorem finRange_3_eq : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
private theorem finRange_4_eq : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
private theorem finRange_5_eq : List.finRange 5 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] := rfl

/-- Exact corner number c_2(Z/2Z) = 2 (pure kernel, zero native_decide). -/
def checkC2Z2 : Bool :=
  (List.finRange 4).all fun r0 =>
    (List.finRange 4).all fun r1 =>
      if (forbRow 2 r0.val 1 &&& r1.val) == 0 && (forbRow 2 r1.val 1 &&& r0.val) == 0 then
        popN 2 r0.val + popN 2 r1.val ≤ 2
      else true

theorem checkC2Z2_valid : checkC2Z2 = true := by decide +kernel

theorem s1_c2_z2_exact :
    (∀ A : Fin 2 → Fin 2 → Bool, IsCornerFree2D 2 A → card2D 2 A ≤ 2) ∧
    (∃ A : Fin 2 → Fin 2 → Bool, IsCornerFree2D 2 A ∧ card2D 2 A = 2) := by
  constructor
  · intro A hFree
    rw [card2D_eq_sum_popN, finRange_2_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    let r0 : Fin 4 := ⟨rowMaskOf 2 A ⟨0, by omega⟩, rowMaskOf_lt 2 A _⟩
    let r1 : Fin 4 := ⟨rowMaskOf 2 A ⟨1, by omega⟩, rowMaskOf_lt 2 A _⟩
    have h01 : (forbRow 2 r0.val 1 &&& r1.val) = 0 := forbRow_pair_zero hFree ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
    have h10 : (forbRow 2 r1.val 1 &&& r0.val) = 0 := forbRow_pair_zero hFree ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
    have hchk := checkC2Z2_valid
    unfold checkC2Z2 at hchk
    simp only [List.all_eq_true] at hchk
    have h := hchk r0 (List.mem_finRange r0) r1 (List.mem_finRange r1)
    simp only [h01, h10, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  · refine ⟨fun _ y => y.val == 1, ?_, by decide⟩
    intro x y d hd ⟨h1, h2, h3⟩
    have := x.isLt; have := y.isLt; have := d.isLt
    simp only [beq_iff_eq] at h1 h2 h3
    omega

/-- Exact corner number c_2(Z/3Z) = 6 (pure kernel, 512 triples, zero native_decide). -/
def checkC2Z3 : Bool :=
  (List.finRange 8).all fun r0 =>
    (List.finRange 8).all fun r1 =>
      if (forbRow 3 r0.val 1 &&& r1.val) == 0 && (forbRow 3 r1.val 2 &&& r0.val) == 0 then
        (List.finRange 8).all fun r2 =>
          if (forbRow 3 r0.val 2 &&& r2.val) == 0 && (forbRow 3 r2.val 1 &&& r0.val) == 0 &&
             (forbRow 3 r1.val 1 &&& r2.val) == 0 && (forbRow 3 r2.val 2 &&& r1.val) == 0 then
            popN 3 r0.val + popN 3 r1.val + popN 3 r2.val ≤ 6
          else true
      else true

theorem checkC2Z3_valid : checkC2Z3 = true := by decide +kernel

theorem s1_c2_z3_exact :
    (∀ A : Fin 3 → Fin 3 → Bool, IsCornerFree2D 3 A → card2D 3 A ≤ 6) ∧
    (∃ A : Fin 3 → Fin 3 → Bool, IsCornerFree2D 3 A ∧ card2D 3 A = 6) := by
  constructor
  · intro A hFree
    rw [card2D_eq_sum_popN, finRange_3_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    let r0 : Fin 8 := ⟨rowMaskOf 3 A ⟨0, by omega⟩, rowMaskOf_lt 3 A _⟩
    let r1 : Fin 8 := ⟨rowMaskOf 3 A ⟨1, by omega⟩, rowMaskOf_lt 3 A _⟩
    let r2 : Fin 8 := ⟨rowMaskOf 3 A ⟨2, by omega⟩, rowMaskOf_lt 3 A _⟩
    have h01 : (forbRow 3 r0.val 1 &&& r1.val) = 0 := forbRow_pair_zero hFree ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
    have h10 : (forbRow 3 r1.val 2 &&& r0.val) = 0 := forbRow_pair_zero hFree ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
    have h02 : (forbRow 3 r0.val 2 &&& r2.val) = 0 := forbRow_pair_zero hFree ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
    have h20 : (forbRow 3 r2.val 1 &&& r0.val) = 0 := forbRow_pair_zero hFree ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
    have h12 : (forbRow 3 r1.val 1 &&& r2.val) = 0 := forbRow_pair_zero hFree ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
    have h21 : (forbRow 3 r2.val 2 &&& r1.val) = 0 := forbRow_pair_zero hFree ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
    have hchk := checkC2Z3_valid
    unfold checkC2Z3 at hchk
    simp only [List.all_eq_true] at hchk
    have h1 := hchk r0 (List.mem_finRange r0) r1 (List.mem_finRange r1)
    simp only [h01, h10, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 r2 (List.mem_finRange r2)
    simp only [h02, h20, h12, h21, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2
  · -- Witness: {(x, y) in (Z/3Z)^2 : (x + 2*y) % 3 != 2}!
    let W : Fin 3 → Fin 3 → Bool := fun x y => ((x.val + 2 * y.val) % 3 != 2)
    refine ⟨W, ?_, by decide⟩
    intro x y d hd ⟨h1, h2, h3⟩
    have hfin : ∀ (x y d : Fin 3), d.val ≠ 0 →
        ¬ (W x y = true ∧
           W ⟨(x.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ y = true ∧
           W x ⟨(y.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ = true) := by decide
    exact hfin x y d hd ⟨h1, h2, h3⟩

/-- Helper: cyclic row shift y -> (y + s) % N preserves 2D corner-freeness and cardinality! -/
private def shiftRows2D (N : Nat) (hN : 0 < N) (s : Nat) (A : Fin N → Fin N → Bool) :
    Fin N → Fin N → Bool :=
  fun x y => A x ⟨(y.val + s) % N, Nat.mod_lt _ hN⟩

private theorem shiftRows2D_cornerFree (N : Nat) (hN : 0 < N) (s : Nat)
    (A : Fin N → Fin N → Bool) (hFree : IsCornerFree2D N A) :
    IsCornerFree2D N (shiftRows2D N hN s A) := by
  intro x y d hd ⟨h1, h2, h3⟩
  let y' : Fin N := ⟨(y.val + s) % N, Nat.mod_lt _ hN⟩
  have hy3 : (⟨(((y.val + d.val) % N) + s) % N, Nat.mod_lt _ hN⟩ : Fin N) =
      ⟨(y'.val + d.val) % N, Nat.mod_lt _ hN⟩ := by
    apply Fin.ext; dsimp [y']
    rw [add_mod_left, add_mod_left]
    congr 1; omega
  dsimp [shiftRows2D] at h1 h2 h3
  rw [hy3] at h3
  exact hFree x y' d hd ⟨h1, h2, h3⟩

private theorem shiftRows2D_rowMask (N : Nat) (hN : 0 < N) (s : Nat)
    (A : Fin N → Fin N → Bool) (y : Fin N) :
    rowMaskOf N (shiftRows2D N hN s A) y =
    rowMaskOf N A ⟨(y.val + s) % N, Nat.mod_lt _ hN⟩ := rfl

/-- Exact corner number c_2(Z/4Z) = 8 (pure kernel, 193 checks, zero native_decide). -/
def checkC2Z4RowGe3 : Bool :=
  (List.finRange 16).all fun r0 =>
    if popN 4 r0.val < 3 then true
    else
      (List.finRange 16).all fun r1 =>
        if (forbRow 4 r0.val 1 &&& r1.val) == 0 && (forbRow 4 r1.val 3 &&& r0.val) == 0 then
          (List.finRange 16).all fun r2 =>
            if (forbRow 4 r0.val 2 &&& r2.val) == 0 && (forbRow 4 r2.val 2 &&& r0.val) == 0 &&
               (forbRow 4 r1.val 1 &&& r2.val) == 0 && (forbRow 4 r2.val 3 &&& r1.val) == 0 then
              (List.finRange 16).all fun r3 =>
                if (forbRow 4 r0.val 3 &&& r3.val) == 0 && (forbRow 4 r3.val 1 &&& r0.val) == 0 &&
                   (forbRow 4 r1.val 2 &&& r3.val) == 0 && (forbRow 4 r3.val 2 &&& r1.val) == 0 &&
                   (forbRow 4 r2.val 1 &&& r3.val) == 0 && (forbRow 4 r3.val 3 &&& r2.val) == 0 then
                  popN 4 r0.val + popN 4 r1.val + popN 4 r2.val + popN 4 r3.val ≤ 8
                else true
            else true
        else true

theorem checkC2Z4RowGe3_valid : checkC2Z4RowGe3 = true := by decide +kernel

theorem s1_c2_z4_exact :
    (∀ A : Fin 4 → Fin 4 → Bool, IsCornerFree2D 4 A → card2D 4 A ≤ 8) ∧
    (∃ A : Fin 4 → Fin 4 → Bool, IsCornerFree2D 4 A ∧ card2D 4 A = 8) := by
  constructor
  · intro A hFree
    have hbound_r0 : ∀ B : Fin 4 → Fin 4 → Bool, IsCornerFree2D 4 B →
        3 ≤ popN 4 (rowMaskOf 4 B ⟨0, by omega⟩) →
        popN 4 (rowMaskOf 4 B ⟨0, by omega⟩) + popN 4 (rowMaskOf 4 B ⟨1, by omega⟩) +
        popN 4 (rowMaskOf 4 B ⟨2, by omega⟩) + popN 4 (rowMaskOf 4 B ⟨3, by omega⟩) ≤ 8 := by
      intro B hBF hge3
      let r0 : Fin 16 := ⟨rowMaskOf 4 B ⟨0, by omega⟩, rowMaskOf_lt 4 B _⟩
      let r1 : Fin 16 := ⟨rowMaskOf 4 B ⟨1, by omega⟩, rowMaskOf_lt 4 B _⟩
      let r2 : Fin 16 := ⟨rowMaskOf 4 B ⟨2, by omega⟩, rowMaskOf_lt 4 B _⟩
      let r3 : Fin 16 := ⟨rowMaskOf 4 B ⟨3, by omega⟩, rowMaskOf_lt 4 B _⟩
      have h01 : (forbRow 4 r0.val 1 &&& r1.val) = 0 := forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h10 : (forbRow 4 r1.val 3 &&& r0.val) = 0 := forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h02 : (forbRow 4 r0.val 2 &&& r2.val) = 0 := forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have h20 : (forbRow 4 r2.val 2 &&& r0.val) = 0 := forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h12 : (forbRow 4 r1.val 1 &&& r2.val) = 0 := forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have h21 : (forbRow 4 r2.val 3 &&& r1.val) = 0 := forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h03 : (forbRow 4 r0.val 3 &&& r3.val) = 0 := forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have h30 : (forbRow 4 r3.val 1 &&& r0.val) = 0 := forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h13 : (forbRow 4 r1.val 2 &&& r3.val) = 0 := forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have h31 : (forbRow 4 r3.val 2 &&& r1.val) = 0 := forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h23 : (forbRow 4 r2.val 1 &&& r3.val) = 0 := forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have h32 : (forbRow 4 r3.val 3 &&& r2.val) = 0 := forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have hchk := checkC2Z4RowGe3_valid
      unfold checkC2Z4RowGe3 at hchk
      simp only [List.all_eq_true] at hchk
      have h1 := hchk r0 (List.mem_finRange r0)
      have hnotlt : ¬ (popN 4 r0.val < 3) := by
        change ¬ (popN 4 (rowMaskOf 4 B ⟨0, by omega⟩) < 3); omega
      simp only [hnotlt, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 r1 (List.mem_finRange r1)
      simp only [h01, h10, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at h2
      have h3 := h2 r2 (List.mem_finRange r2)
      simp only [h02, h20, h12, h21, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at h3
      have h4 := h3 r3 (List.mem_finRange r3)
      simp only [h03, h30, h13, h31, h23, h32, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h4
      exact h4
    rw [card2D_eq_sum_popN, finRange_4_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    by_cases h0 : 3 ≤ popN 4 (rowMaskOf 4 A ⟨0, by omega⟩)
    · exact hbound_r0 A hFree h0
    · by_cases h1 : 3 ≤ popN 4 (rowMaskOf 4 A ⟨1, by omega⟩)
      · have hb := hbound_r0 (shiftRows2D 4 (by omega) 1 A) (shiftRows2D_cornerFree 4 (by omega) 1 A hFree) h1
        simp only [shiftRows2D_rowMask, Nat.reduceAdd, Nat.reduceMod] at hb; omega
      · by_cases h2 : 3 ≤ popN 4 (rowMaskOf 4 A ⟨2, by omega⟩)
        · have hb := hbound_r0 (shiftRows2D 4 (by omega) 2 A) (shiftRows2D_cornerFree 4 (by omega) 2 A hFree) h2
          simp only [shiftRows2D_rowMask, Nat.reduceAdd, Nat.reduceMod] at hb; omega
        · by_cases h3 : 3 ≤ popN 4 (rowMaskOf 4 A ⟨3, by omega⟩)
          · have hb := hbound_r0 (shiftRows2D 4 (by omega) 3 A) (shiftRows2D_cornerFree 4 (by omega) 3 A hFree) h3
            simp only [shiftRows2D_rowMask, Nat.reduceAdd, Nat.reduceMod] at hb; omega
          · omega
  · -- Witness rows (1, 3, 14, 9) -> cardinality 8, zero corners!
    let W : Fin 4 → Fin 4 → Bool := fun x y =>
      let m := match y.val with | 0 => 1 | 1 => 3 | 2 => 14 | _ => 9
      m.testBit x.val
    refine ⟨W, ?_, by decide⟩
    intro x y d hd ⟨h1, h2, h3⟩
    have hfin : ∀ (x y d : Fin 4), d.val ≠ 0 →
        ¬ (W x y = true ∧
           W ⟨(x.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩ y = true ∧
           W x ⟨(y.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩ = true) := by decide
    exact hfin x y d hd ⟨h1, h2, h3⟩

/-- Exact corner number c_2(Z/5Z) = 12 (pure kernel, zero native_decide!):
    - Check 1 (32 masks): if any row r0 has popN 5 r0 >= 4, the forbidden masks force total <= 12!
    - Check 2 (10 size-3 masks -> unique AGL(1,5) orbit r0 = 7, only 12 surviving quadruples):
      if all rows have popN 5 <= 3 and r0 = 7 = {0,1,2}, total <= 11 <= 12! -/
def checkC2Z5RowGe4 : Bool :=
  (List.finRange 32).all fun r0 =>
    if popN 5 r0.val < 4 then true
    else
      popN 5 r0.val +
        popN 5 (31 ^^^ forbRow 5 r0.val 1) +
        popN 5 (31 ^^^ forbRow 5 r0.val 2) +
        popN 5 (31 ^^^ forbRow 5 r0.val 3) +
        popN 5 (31 ^^^ forbRow 5 r0.val 4) ≤ 12

theorem checkC2Z5RowGe4_valid : checkC2Z5RowGe4 = true := by decide +kernel

/-- Exact AGL(1,5) map on (Z/5Z)^2: (x, y) -> ((a * x + b) % 5, (a * y + c) % 5) with a in {1,2,3,4}
    preserves ALL 2D corners! For every 5-bit mask m of popcount 3, there exists (a, b) mapping m to 7 = {0,1,2}. -/
def checkAGL15Size3 : Bool :=
  (List.finRange 32).all fun m =>
    if popN 5 m.val != 3 then true
    else
      [1, 2, 3, 4].any fun a =>
        (List.finRange 5).any fun b =>
          (List.finRange 5).all fun x =>
            m.val.testBit ((a * x.val + b.val) % 5) == (x.val < 3)

theorem checkAGL15Size3_valid : checkAGL15Size3 = true := by decide +kernel

def checkC2Z5RowEq7 : Bool :=
  let r0 := 7
  (List.finRange 32).all fun r1 =>
    if popN 5 r1.val ≤ 3 && (forbRow 5 r0 1 &&& r1.val) == 0 && (forbRow 5 r1.val 4 &&& r0) == 0 then
      (List.finRange 32).all fun r2 =>
        if popN 5 r2.val ≤ 3 && (forbRow 5 r0 2 &&& r2.val) == 0 && (forbRow 5 r2.val 3 &&& r0) == 0 &&
           (forbRow 5 r1.val 1 &&& r2.val) == 0 && (forbRow 5 r2.val 4 &&& r1.val) == 0 then
          (List.finRange 32).all fun r3 =>
            if popN 5 r3.val ≤ 3 && (forbRow 5 r0 3 &&& r3.val) == 0 && (forbRow 5 r3.val 2 &&& r0) == 0 &&
               (forbRow 5 r1.val 2 &&& r3.val) == 0 && (forbRow 5 r3.val 3 &&& r1.val) == 0 &&
               (forbRow 5 r2.val 1 &&& r3.val) == 0 && (forbRow 5 r3.val 4 &&& r2.val) == 0 then
              (List.finRange 32).all fun r4 =>
                if popN 5 r4.val ≤ 3 && (forbRow 5 r0 4 &&& r4.val) == 0 && (forbRow 5 r4.val 1 &&& r0) == 0 &&
                   (forbRow 5 r1.val 3 &&& r4.val) == 0 && (forbRow 5 r4.val 2 &&& r1.val) == 0 &&
                   (forbRow 5 r2.val 2 &&& r4.val) == 0 && (forbRow 5 r4.val 3 &&& r2.val) == 0 &&
                   (forbRow 5 r3.val 1 &&& r4.val) == 0 && (forbRow 5 r4.val 4 &&& r3.val) == 0 then
                  popN 5 r0 + popN 5 r1.val + popN 5 r2.val + popN 5 r3.val + popN 5 r4.val ≤ 12
                else true
            else true
        else true
    else true

theorem checkC2Z5RowEq7_valid : checkC2Z5RowEq7 = true := by decide +kernel

private theorem popN5_le_compl (f m : Nat) (hf : f < 32) (hm : m < 32) (hdisj : (f &&& m) = 0) :
    popN 5 m ≤ popN 5 (31 ^^^ f) := by
  have hfin : ∀ (f m : Fin 32), (f.val &&& m.val) = 0 → popN 5 m.val ≤ popN 5 (31 ^^^ f.val) := by
    decide +kernel
  exact hfin ⟨f, hf⟩ ⟨m, hm⟩ hdisj

private theorem forbRow5_lt (m d : Nat) : forbRow 5 m d < 32 := by
  unfold forbRow
  have haux : ∀ (l : List (Fin 5)) (acc : Nat), acc < 32 →
      l.foldl (fun a x => if m.testBit x.val && m.testBit ((x.val + d) % 5) then a ||| (1 <<< x.val) else a) acc < 32 := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha; simp only [List.foldl_cons]; apply ih
      cases m.testBit hd.val && m.testBit ((hd.val + d) % 5)
      · exact ha
      · have hpow : 1 <<< hd.val < 32 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) hd.isLt
        exact Nat.or_lt_two_pow (n := 5) ha hpow
  exact haux (List.finRange 5) 0 (by omega)

/-- Affine rescaling (x, y) -> ((a * x + b) % 5, (a * y + c) % 5) preserves 2D corners & row popcounts! -/
private def agl2D5 (a b c : Nat) (A : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 → Bool :=
  fun x y => A ⟨(a * x.val + b) % 5, Nat.mod_lt _ (by omega)⟩ ⟨(a * y.val + c) % 5, Nat.mod_lt _ (by omega)⟩

private theorem agl2D5_cornerFree (a b c : Nat) (ha : a ∈ [1, 2, 3, 4])
    (A : Fin 5 → Fin 5 → Bool) (hFree : IsCornerFree2D 5 A) :
    IsCornerFree2D 5 (agl2D5 a b c A) := by
  intro x y d hd ⟨h1, h2, h3⟩
  let x' : Fin 5 := ⟨(a * x.val + b) % 5, Nat.mod_lt _ (by omega)⟩
  let y' : Fin 5 := ⟨(a * y.val + c) % 5, Nat.mod_lt _ (by omega)⟩
  let d' : Fin 5 := ⟨(a * d.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hd' : d'.val ≠ 0 := by
    have hfin : ∀ (a : Fin 5) (d : Fin 5), a.val ≠ 0 → d.val ≠ 0 → (a.val * d.val) % 5 ≠ 0 := by decide
    have ha1 : a < 5 ∧ a ≠ 0 := by simp at ha; omega
    exact hfin ⟨a, ha1.1⟩ d ha1.2 hd
  have hx2 : (⟨(a * ((x.val + d.val) % 5) + b) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      ⟨(x'.val + d'.val) % 5, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp [x', d']
    have h1' : (a * ((x.val + d.val) % 5)) % 5 = (a * (x.val + d.val)) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hL : (a * ((x.val + d.val) % 5) + b) % 5 = (a * (x.val + d.val) + b) % 5 := by
      rw [Nat.add_mod, h1', ← Nat.add_mod]
    have hR : ((a * x.val + b) % 5 + (a * d.val) % 5) % 5 = (a * x.val + b + a * d.val) % 5 :=
      (Nat.add_mod ..).symm
    rw [hL, hR, Nat.mul_add]; congr 1; omega
  have hy3 : (⟨(a * ((y.val + d.val) % 5) + c) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
      ⟨(y'.val + d'.val) % 5, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp [y', d']
    have h1' : (a * ((y.val + d.val) % 5)) % 5 = (a * (y.val + d.val)) % 5 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hL : (a * ((y.val + d.val) % 5) + c) % 5 = (a * (y.val + d.val) + c) % 5 := by
      rw [Nat.add_mod, h1', ← Nat.add_mod]
    have hR : ((a * y.val + c) % 5 + (a * d.val) % 5) % 5 = (a * y.val + c + a * d.val) % 5 :=
      (Nat.add_mod ..).symm
    rw [hL, hR, Nat.mul_add]; congr 1; omega
  dsimp [agl2D5] at h1 h2 h3
  rw [hx2] at h2; rw [hy3] at h3
  exact hFree x' y' d' hd' ⟨h1, h2, h3⟩

private theorem agl2D5_pop_row (a b c : Nat) (ha : a ∈ [1, 2, 3, 4])
    (A : Fin 5 → Fin 5 → Bool) (y : Fin 5) :
    popN 5 (rowMaskOf 5 (agl2D5 a b c A) y) =
    popN 5 (rowMaskOf 5 A ⟨(a * y.val + c) % 5, Nat.mod_lt _ (by omega)⟩) := by
  -- Every bijection x -> (a * x + b) % 5 on Fin 5 preserves row popcount!
  let y' : Fin 5 := ⟨(a * y.val + c) % 5, Nat.mod_lt _ (by omega)⟩
  let φ : Fin 5 → Fin 5 := fun x => ⟨(a * x.val + b) % 5, Nat.mod_lt _ (by omega)⟩
  have hbij : ∃ ψ : Fin 5 → Fin 5, (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x) := by
    have ha_inv : ∃ ainv : Nat, (a * ainv) % 5 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
    obtain ⟨ainv, hinv⟩ := ha_inv
    let ψ : Fin 5 → Fin 5 := fun u => ⟨(ainv * (u.val + (5 - b % 5))) % 5, Nat.mod_lt _ (by omega)⟩
    refine ⟨ψ, ?_, ?_⟩
    · intro x; apply Fin.ext; dsimp [φ, ψ]
      have hfin : ∀ (a ainv b x : Fin 5), (a.val * ainv.val) % 5 = 1 →
          (ainv.val * ((a.val * x.val + b.val) % 5 + (5 - b.val % 5))) % 5 = x.val := by decide
      have ha_lt : a < 5 := by simp at ha; omega
      have hb_mod : (a * x.val + b) % 5 = (a * x.val + b % 5) % 5 := (add_mod_right ..).symm
      have hai_mod : (ainv * ((a * x.val + b % 5) % 5 + (5 - b % 5))) % 5 =
          ((ainv % 5) * ((a * x.val + b % 5) % 5 + (5 - (b % 5) % 5))) % 5 := by
        rw [Nat.mod_mod, mul_mod_left]
      have hinv' : (a * (ainv % 5)) % 5 = 1 := by rw [mul_mod_right]; exact hinv
      rw [hb_mod, hai_mod]
      exact hfin ⟨a, ha_lt⟩ ⟨ainv % 5, Nat.mod_lt _ (by omega)⟩ ⟨b % 5, Nat.mod_lt _ (by omega)⟩ x hinv'
    · intro u; apply Fin.ext; dsimp [φ, ψ]
      have hfin : ∀ (a ainv b u : Fin 5), (a.val * ainv.val) % 5 = 1 →
          (a.val * ((ainv.val * (u.val + (5 - b.val % 5))) % 5) + b.val) % 5 = u.val := by decide
      have ha_lt : a < 5 := by simp at ha; omega
      have hb_mod : (a * ((ainv * (u.val + (5 - b % 5))) % 5) + b) % 5 =
          (a * (((ainv % 5) * (u.val + (5 - (b % 5) % 5))) % 5) + b % 5) % 5 := by
        rw [← add_mod_right, Nat.mod_mod, mul_mod_left]
      have hinv' : (a * (ainv % 5)) % 5 = 1 := by rw [mul_mod_right]; exact hinv
      rw [hb_mod]
      exact hfin ⟨a, ha_lt⟩ ⟨ainv % 5, Nat.mod_lt _ (by omega)⟩ ⟨b % 5, Nat.mod_lt _ (by omega)⟩ u hinv'
  obtain ⟨ψ, hleft, hright⟩ := hbij
  have hcast : ∀ f : Fin 5 → Bool,
      (((List.finRange 5).foldl (fun acc x => acc + if f x then 1 else 0) 0 : Nat) : Int) =
      sumFin 5 (fun x => if f x then 1 else 0) := by
    intro f; unfold sumFin
    have haux : ∀ (l : List (Fin 5)) (acc : Nat),
        ((l.foldl (fun a x => a + if f x then 1 else 0) acc : Nat) : Int) =
        (acc : Int) + (l.map (fun x => if f x then (1 : Int) else 0)).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]; cases f hd <;> simp <;> omega
    have h0 := haux (List.finRange 5) 0
    simp only [Int.natCast_zero, Int.zero_add] at h0; exact h0
  have hsum_eq : sumFin 5 (fun x => if (rowMaskOf 5 (agl2D5 a b c A) y).testBit x.val then 1 else 0) =
      sumFin 5 (fun u => if (rowMaskOf 5 A y').testBit u.val then 1 else 0) := by
    rw [← sumFin_bij φ ψ hleft hright (f := fun u => if (rowMaskOf 5 A y').testBit u.val then 1 else 0)]
    apply sumFin_congr; intro x
    rw [testBit_rowMaskOf, testBit_rowMaskOf]; rfl
  unfold popN
  have h1 := hcast (fun x => (rowMaskOf 5 (agl2D5 a b c A) y).testBit x.val)
  have h2 := hcast (fun u => (rowMaskOf 5 A y').testBit u.val)
  dsimp [y'] at h2 hsum_eq
  omega

private theorem agl2D5_card (a b c : Nat) (ha : a ∈ [1, 2, 3, 4]) (A : Fin 5 → Fin 5 → Bool) :
    card2D 5 (agl2D5 a b c A) = card2D 5 A := by
  rw [card2D_eq_sum_popN, card2D_eq_sum_popN]
  have hcast : ∀ f : Fin 5 → Nat,
      (((List.finRange 5).foldl (fun acc y => acc + f y) 0 : Nat) : Int) =
      sumFin 5 (fun y => (f y : Int)) := by
    intro f; unfold sumFin
    have haux : ∀ (l : List (Fin 5)) (acc : Nat),
        ((l.foldl (fun s y => s + f y) acc : Nat) : Int) =
        (acc : Int) + (l.map (fun y => (f y : Int))).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, Int.natCast_add]; omega
    have h0 := haux (List.finRange 5) 0
    simp only [Int.natCast_zero, Int.zero_add] at h0; exact h0
  let φ : Fin 5 → Fin 5 := fun y => ⟨(a * y.val + c) % 5, Nat.mod_lt _ (by omega)⟩
  have ha_inv : ∃ ainv : Nat, (a * ainv) % 5 = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  obtain ⟨ainv, hinv⟩ := ha_inv
  let ψ : Fin 5 → Fin 5 := fun u => ⟨(ainv * (u.val + (5 - c % 5))) % 5, Nat.mod_lt _ (by omega)⟩
  have hleft : ∀ y : Fin 5, ψ (φ y) = y := by
    intro y; apply Fin.ext; dsimp [φ, ψ]
    have hfin : ∀ (a ainv c y : Fin 5), (a.val * ainv.val) % 5 = 1 →
        (ainv.val * ((a.val * y.val + c.val) % 5 + (5 - c.val % 5))) % 5 = y.val := by decide
    have ha_lt : a < 5 := by simp at ha; omega
    have hc_mod : (a * y.val + c) % 5 = (a * y.val + c % 5) % 5 := (add_mod_right ..).symm
    have hai_mod : (ainv * ((a * y.val + c % 5) % 5 + (5 - c % 5))) % 5 =
        ((ainv % 5) * ((a * y.val + c % 5) % 5 + (5 - (c % 5) % 5))) % 5 := by
      rw [Nat.mod_mod, mul_mod_left]
    have hinv' : (a * (ainv % 5)) % 5 = 1 := by rw [mul_mod_right]; exact hinv
    rw [hc_mod, hai_mod]
    exact hfin ⟨a, ha_lt⟩ ⟨ainv % 5, Nat.mod_lt _ (by omega)⟩ ⟨c % 5, Nat.mod_lt _ (by omega)⟩ y hinv'
  have hright : ∀ u : Fin 5, φ (ψ u) = u := by
    intro u; apply Fin.ext; dsimp [φ, ψ]
    have hfin : ∀ (a ainv c u : Fin 5), (a.val * ainv.val) % 5 = 1 →
        (a.val * ((ainv.val * (u.val + (5 - c.val % 5))) % 5) + c.val) % 5 = u.val := by decide
    have ha_lt : a < 5 := by simp at ha; omega
    have hc_mod : (a * ((ainv * (u.val + (5 - c % 5))) % 5) + c) % 5 =
        (a * (((ainv % 5) * (u.val + (5 - (c % 5) % 5))) % 5) + c % 5) % 5 := by
      rw [← add_mod_right, Nat.mod_mod, mul_mod_left]
    have hinv' : (a * (ainv % 5)) % 5 = 1 := by rw [mul_mod_right]; exact hinv
    rw [hc_mod]
    exact hfin ⟨a, ha_lt⟩ ⟨ainv % 5, Nat.mod_lt _ (by omega)⟩ ⟨c % 5, Nat.mod_lt _ (by omega)⟩ u hinv'
  have hsum : sumFin 5 (fun y => (popN 5 (rowMaskOf 5 (agl2D5 a b c A) y) : Int)) =
      sumFin 5 (fun u => (popN 5 (rowMaskOf 5 A u) : Int)) := by
    rw [← sumFin_bij φ ψ hleft hright (f := fun u => (popN 5 (rowMaskOf 5 A u) : Int))]
    apply sumFin_congr; intro y
    rw [agl2D5_pop_row a b c ha]
  have h1 := hcast (fun y => popN 5 (rowMaskOf 5 (agl2D5 a b c A) y))
  have h2 := hcast (fun u => popN 5 (rowMaskOf 5 A u))
  omega

theorem s1_c2_z5_exact :
    (∀ A : Fin 5 → Fin 5 → Bool, IsCornerFree2D 5 A → card2D 5 A ≤ 12) ∧
    (∃ A : Fin 5 → Fin 5 → Bool, IsCornerFree2D 5 A ∧ card2D 5 A = 12) := by
  constructor
  · intro A hFree
    -- Case 1: if some row has pop >= 4, cyclic shift to row 0 and apply checkC2Z5RowGe4!
    have hge4_case : ∀ B : Fin 5 → Fin 5 → Bool, IsCornerFree2D 5 B →
        4 ≤ popN 5 (rowMaskOf 5 B ⟨0, by omega⟩) →
        popN 5 (rowMaskOf 5 B ⟨0, by omega⟩) + popN 5 (rowMaskOf 5 B ⟨1, by omega⟩) +
        popN 5 (rowMaskOf 5 B ⟨2, by omega⟩) + popN 5 (rowMaskOf 5 B ⟨3, by omega⟩) +
        popN 5 (rowMaskOf 5 B ⟨4, by omega⟩) ≤ 12 := by
      intro B hBF hge4
      let r0 : Fin 32 := ⟨rowMaskOf 5 B ⟨0, by omega⟩, rowMaskOf_lt 5 B _⟩
      have h1 := popN5_le_compl (forbRow 5 r0.val 1) (rowMaskOf 5 B ⟨1, by omega⟩)
        (forbRow5_lt _ _) (rowMaskOf_lt 5 B _) (cornerFree2D_forbRow_zero 5 B hBF ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))
      have h2 := popN5_le_compl (forbRow 5 r0.val 2) (rowMaskOf 5 B ⟨2, by omega⟩)
        (forbRow5_lt _ _) (rowMaskOf_lt 5 B _) (cornerFree2D_forbRow_zero 5 B hBF ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp))
      have h3 := popN5_le_compl (forbRow 5 r0.val 3) (rowMaskOf 5 B ⟨3, by omega⟩)
        (forbRow5_lt _ _) (rowMaskOf_lt 5 B _) (cornerFree2D_forbRow_zero 5 B hBF ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp))
      have h4 := popN5_le_compl (forbRow 5 r0.val 4) (rowMaskOf 5 B ⟨4, by omega⟩)
        (forbRow5_lt _ _) (rowMaskOf_lt 5 B _) (cornerFree2D_forbRow_zero 5 B hBF ⟨0, by omega⟩ ⟨4, by omega⟩ (by simp))
      have hchk := checkC2Z5RowGe4_valid
      unfold checkC2Z5RowGe4 at hchk
      simp only [List.all_eq_true] at hchk
      have h0 := hchk r0 (List.mem_finRange r0)
      have hnotlt : ¬ (popN 5 r0.val < 4) := by
        change ¬ (popN 5 (rowMaskOf 5 B ⟨0, by omega⟩) < 4); omega
      simp only [hnotlt, ↓reduceIte, decide_eq_true_eq] at h0
      have h0' : popN 5 (rowMaskOf 5 B ⟨0, by omega⟩) +
             popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 1) +
             popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 2) +
             popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 3) +
             popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 4) ≤ 12 := h0
      have h1' : popN 5 (rowMaskOf 5 B ⟨1, by omega⟩) ≤ popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 1) := h1
      have h2' : popN 5 (rowMaskOf 5 B ⟨2, by omega⟩) ≤ popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 2) := h2
      have h3' : popN 5 (rowMaskOf 5 B ⟨3, by omega⟩) ≤ popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 3) := h3
      have h4' : popN 5 (rowMaskOf 5 B ⟨4, by omega⟩) ≤ popN 5 (31 ^^^ forbRow 5 (rowMaskOf 5 B ⟨0, by omega⟩) 4) := h4
      omega
    -- Case 2: if all rows have pop <= 3 and some row has pop = 3, AGL(1,5) maps that row to 7!
    have hrow7_case : ∀ B : Fin 5 → Fin 5 → Bool, IsCornerFree2D 5 B →
        (∀ y : Fin 5, popN 5 (rowMaskOf 5 B y) ≤ 3) →
        rowMaskOf 5 B ⟨0, by omega⟩ = 7 →
        card2D 5 B ≤ 12 := by
      intro B hBF hle3 hr0
      rw [card2D_eq_sum_popN, finRange_5_eq]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hr0]
      let r1 : Fin 32 := ⟨rowMaskOf 5 B ⟨1, by omega⟩, rowMaskOf_lt 5 B _⟩
      let r2 : Fin 32 := ⟨rowMaskOf 5 B ⟨2, by omega⟩, rowMaskOf_lt 5 B _⟩
      let r3 : Fin 32 := ⟨rowMaskOf 5 B ⟨3, by omega⟩, rowMaskOf_lt 5 B _⟩
      let r4 : Fin 32 := ⟨rowMaskOf 5 B ⟨4, by omega⟩, rowMaskOf_lt 5 B _⟩
      have h01 : (forbRow 5 7 1 &&& r1.val) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h10 : (forbRow 5 r1.val 4 &&& 7) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h02 : (forbRow 5 7 2 &&& r2.val) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have h20 : (forbRow 5 r2.val 3 &&& 7) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h12 : (forbRow 5 r1.val 1 &&& r2.val) = 0 := forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have h21 : (forbRow 5 r2.val 4 &&& r1.val) = 0 := forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h03 : (forbRow 5 7 3 &&& r3.val) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have h30 : (forbRow 5 r3.val 2 &&& 7) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h13 : (forbRow 5 r1.val 2 &&& r3.val) = 0 := forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have h31 : (forbRow 5 r3.val 3 &&& r1.val) = 0 := forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h23 : (forbRow 5 r2.val 1 &&& r3.val) = 0 := forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have h32 : (forbRow 5 r3.val 4 &&& r2.val) = 0 := forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have h04 : (forbRow 5 7 4 &&& r4.val) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨4, by omega⟩ (by simp) (by simp)
      have h40 : (forbRow 5 r4.val 1 &&& 7) = 0 := hr0 ▸ forbRow_pair_zero hBF ⟨4, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
      have h14 : (forbRow 5 r1.val 3 &&& r4.val) = 0 := forbRow_pair_zero hBF ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by simp) (by simp)
      have h41 : (forbRow 5 r4.val 2 &&& r1.val) = 0 := forbRow_pair_zero hBF ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
      have h24 : (forbRow 5 r2.val 2 &&& r4.val) = 0 := forbRow_pair_zero hBF ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ (by simp) (by simp)
      have h42 : (forbRow 5 r4.val 3 &&& r2.val) = 0 := forbRow_pair_zero hBF ⟨4, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
      have h34 : (forbRow 5 r3.val 1 &&& r4.val) = 0 := forbRow_pair_zero hBF ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ (by simp) (by simp)
      have h43 : (forbRow 5 r4.val 4 &&& r3.val) = 0 := forbRow_pair_zero hBF ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp)
      have hp1 : popN 5 r1.val ≤ 3 := hle3 ⟨1, by omega⟩
      have hp2 : popN 5 r2.val ≤ 3 := hle3 ⟨2, by omega⟩
      have hp3 : popN 5 r3.val ≤ 3 := hle3 ⟨3, by omega⟩
      have hp4 : popN 5 r4.val ≤ 3 := hle3 ⟨4, by omega⟩
      have hchk := checkC2Z5RowEq7_valid
      unfold checkC2Z5RowEq7 at hchk
      simp only [List.all_eq_true] at hchk
      have c1 := hchk r1 (List.mem_finRange r1)
      simp only [hp1, decide_true, h01, h10, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at c1
      have c2 := c1 r2 (List.mem_finRange r2)
      simp only [hp2, decide_true, h02, h20, h12, h21, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at c2
      have c3 := c2 r3 (List.mem_finRange r3)
      simp only [hp3, decide_true, h03, h30, h13, h31, h23, h32, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at c3
      have c4 := c3 r4 (List.mem_finRange r4)
      simp only [hp4, decide_true, h04, h40, h14, h41, h24, h42, h34, h43, beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at c4
      exact c4
    -- Dispatch on maximum row popcount!
    by_cases hex4 : ∃ y : Fin 5, 4 ≤ popN 5 (rowMaskOf 5 A y)
    · obtain ⟨y, hy⟩ := hex4
      rw [card2D_eq_sum_popN, finRange_5_eq]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      have hb := hge4_case (shiftRows2D 5 (by omega) y.val A) (shiftRows2D_cornerFree 5 (by omega) y.val A hFree) (by
        rw [shiftRows2D_rowMask]; have : (⟨(0 + y.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = y := Fin.ext (by simp [Nat.mod_eq_of_lt y.isLt]); rwa [this])
      simp only [shiftRows2D_rowMask] at hb
      match y with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
        simp only [Nat.reduceAdd, Nat.reduceMod] at hb; omega
    · have hle3 : ∀ y : Fin 5, popN 5 (rowMaskOf 5 A y) ≤ 3 := by
        intro y; apply Classical.byContradiction; intro hgt; exact hex4 ⟨y, by omega⟩
      by_cases hex3 : ∃ y : Fin 5, popN 5 (rowMaskOf 5 A y) = 3
      · obtain ⟨y, hy⟩ := hex3
        let m : Fin 32 := ⟨rowMaskOf 5 A y, rowMaskOf_lt 5 A y⟩
        have hagl := checkAGL15Size3_valid
        unfold checkAGL15Size3 at hagl
        simp only [List.all_eq_true] at hagl
        have hm := hagl m (List.mem_finRange m)
        have hne3 : (popN 5 m.val != 3) = false := by simp [m, hy]
        simp only [hne3, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hm
        obtain ⟨a, ha, b, _, hall⟩ := hm
        simp only [List.all_eq_true] at hall
        let B := agl2D5 a b.val y.val A
        have hBF := agl2D5_cornerFree a b.val y.val ha A hFree
        have hBle3 : ∀ u : Fin 5, popN 5 (rowMaskOf 5 B u) ≤ 3 := by
          intro u; rw [agl2D5_pop_row a b.val y.val ha]; exact hle3 _
        have hBr0 : rowMaskOf 5 B ⟨0, by omega⟩ = 7 := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 5
          · let x : Fin 5 := ⟨k, hk⟩
            have htb := testBit_rowMaskOf 5 B ⟨0, by omega⟩ x
            have hx := hall x (List.mem_finRange x)
            simp only [beq_iff_eq] at hx
            change (rowMaskOf 5 B ⟨0, by omega⟩).testBit x.val = (7 : Nat).testBit x.val
            rw [htb]; dsimp [B, agl2D5]
            have hy0 : (⟨(0 + y.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = y :=
              Fin.ext (by simp [Nat.mod_eq_of_lt y.isLt])
            dsimp [m] at hx
            rw [hy0, ← testBit_rowMaskOf 5 A y, hx]
            have hfin : ∀ u : Fin 5, decide (u.val < 3) = (7 : Nat).testBit u.val := by decide
            exact hfin x
          · have hltB := rowMaskOf_lt 5 B ⟨0, by omega⟩
            have h1 := testBit_false_of_lt (Nat.lt_of_lt_of_le hltB (Nat.pow_le_pow_right (by omega) (show 5 ≤ k by omega)))
            have h2 := testBit_false_of_lt (Nat.lt_of_lt_of_le (show 7 < 2 ^ 5 by decide) (Nat.pow_le_pow_right (by omega) (show 5 ≤ k by omega)))
            rw [h1, h2]
        rw [← agl2D5_card a b.val y.val ha A]
        exact hrow7_case B hBF hBle3 hBr0
      · -- All 5 rows have pop <= 2 -> total <= 10 <= 12!
        have hle2 : ∀ y : Fin 5, popN 5 (rowMaskOf 5 A y) ≤ 2 := by
          intro y; have h3 := hle3 y; have hne : popN 5 (rowMaskOf 5 A y) ≠ 3 := fun e => hex3 ⟨y, e⟩; omega
        rw [card2D_eq_sum_popN, finRange_5_eq]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
        have := hle2 ⟨0, by omega⟩; have := hle2 ⟨1, by omega⟩; have := hle2 ⟨2, by omega⟩
        have := hle2 ⟨3, by omega⟩; have := hle2 ⟨4, by omega⟩; omega
  · -- Witness rows (15, 24, 20, 18, 17): {(x,y) : x=4 ∨ y=0 ∨ x+y=4} \ {(4,0)} -> size 12!
    let W : Fin 5 → Fin 5 → Bool := fun x y =>
      let m := match y.val with | 0 => 15 | 1 => 24 | 2 => 20 | 3 => 18 | _ => 17
      m.testBit x.val
    refine ⟨W, ?_, by decide⟩
    intro x y d hd ⟨h1, h2, h3⟩
    have hfin : ∀ (x y d : Fin 5), d.val ≠ 0 →
        ¬ (W x y = true ∧
           W ⟨(x.val + d.val) % 5, Nat.mod_lt _ (by omega)⟩ y = true ∧
           W x ⟨(y.val + d.val) % 5, Nat.mod_lt _ (by omega)⟩ = true) := by decide
    exact hfin x y d hd ⟨h1, h2, h3⟩

/-- Exact 3D corner number c_3(Z/3Z) = 18 (pure kernel, 512-mask zero-branching certificate!). -/
def IsCornerFree3DZ3 (A : Fin 3 → Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ (x y z d : Fin 3), d.val ≠ 0 →
    ¬ (A x y z = true ∧
       A ⟨(x.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ y z = true ∧
       A x ⟨(y.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ z = true ∧
       A x y ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ = true)

def card3DZ3 (A : Fin 3 → Fin 3 → Fin 3 → Bool) : Nat :=
  (List.finRange 3).foldl (fun acc z =>
    acc + (List.finRange 3).foldl (fun a1 x =>
      a1 + (List.finRange 3).foldl (fun a2 y => a2 + if A x y z then 1 else 0) 0) 0) 0

def sliceMask3 (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) : Nat :=
  (List.finRange 9).foldl (fun acc i =>
    if A ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ z then acc ||| (1 <<< i.val) else acc) 0

def cornerShadow3 (m d : Nat) : Nat :=
  (List.finRange 9).foldl (fun acc i =>
    let x := i.val / 3
    let y := i.val % 3
    let p1 := ((x + d) % 3) * 3 + y
    let p2 := x * 3 + (y + d) % 3
    if m.testBit i.val && m.testBit p1 && m.testBit p2 then acc ||| (1 <<< i.val) else acc) 0

def checkC3Z3Slices : Bool :=
  (List.finRange 512).all fun s0 =>
    let p0 := popN 9 s0.val
    if p0 < 7 then true
    else
      let m1 := 511 ^^^ cornerShadow3 s0.val 1
      let m2 := 511 ^^^ cornerShadow3 s0.val 2
      let ub := p0 + popN 9 m1 + popN 9 m2
      if ub ≤ 18 then true
      else if ub == 19 then
        !((cornerShadow3 m1 1 &&& m2) == 0 && (cornerShadow3 m1 2 &&& s0.val) == 0 &&
          (cornerShadow3 m2 1 &&& s0.val) == 0 && (cornerShadow3 m2 2 &&& m1) == 0)
      else false

theorem checkC3Z3Slices_valid : checkC3Z3Slices = true := by decide +kernel

private theorem testBit_sliceMask3 (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) (i : Fin 9) :
    (sliceMask3 A z).testBit i.val = A ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ z := by
  unfold sliceMask3
  have haux : ∀ (l : List (Fin 9)) (acc : Nat),
      (l.foldl (fun a j => if A ⟨j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩ z then a ||| (1 <<< j.val) else a) acc).testBit i.val =
      (acc.testBit i.val || (i ∈ l && A ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ z)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
      let P : Fin 9 → Bool := fun j => A ⟨j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩ z
      have hstep : (if P hd then acc ||| (1 <<< hd.val) else acc).testBit i.val =
          (acc.testBit i.val || (hd == i && P i)) := by
        by_cases hhi : hd = i
        · subst hhi; cases hP : P hd
          · simp
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
            rw [testBit_or_shift_s1]; simp
        · have hne : hd.val ≠ i.val := fun e => hhi (Fin.ext e)
          have hbeq : (hd == i) = false := by simp [hhi]
          have hbeq2 : (hd.val == i.val) = false := by simp [hne]
          simp only [hbeq, Bool.false_and, Bool.or_false]
          cases P hd
          · rfl
          · simp only [↓reduceIte]; rw [testBit_or_shift_s1, hbeq2, Bool.or_false]
      change ((if P hd then acc ||| (1 <<< hd.val) else acc).testBit i.val || (i ∈ tl && P i)) = _
      rw [hstep]
      by_cases hhi : hd = i
      · subst hhi; simp only [beq_self_eq_true, true_or, decide_true, Bool.true_and]
        dsimp [P]
        cases acc.testBit hd.val <;> cases A ⟨hd.val / 3, by omega⟩ ⟨hd.val % 3, by omega⟩ z <;> cases decide (hd ∈ tl) <;> rfl
      · have hbeq : (hd == i) = false := by simp [hhi]
        have hmem : (i = hd ∨ i ∈ tl) ↔ i ∈ tl := by
          constructor
          · rintro (rfl | h); exact absurd rfl hhi; exact h
          · exact Or.inr
        simp [hbeq, hmem, P]
  rw [haux (List.finRange 9) 0]; simp [List.mem_finRange]

private theorem sliceMask3_lt (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) :
    sliceMask3 A z < 512 := by
  unfold sliceMask3
  have haux : ∀ (l : List (Fin 9)) (acc : Nat), acc < 512 →
      l.foldl (fun a j => if A ⟨j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩ z then a ||| (1 <<< j.val) else a) acc < 512 := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha; simp only [List.foldl_cons]; apply ih
      cases A ⟨hd.val / 3, by omega⟩ ⟨hd.val % 3, by omega⟩ z
      · exact ha
      · have hpow : 1 <<< hd.val < 512 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hd.isLt) (by simp)
        exact Nat.or_lt_two_pow (n := 9) ha hpow
  exact haux (List.finRange 9) 0 (by omega)

private theorem testBit_cornerShadow3 (m d : Nat) (i : Fin 9) :
    (cornerShadow3 m d).testBit i.val =
    (m.testBit i.val && m.testBit (((i.val / 3 + d) % 3) * 3 + i.val % 3) &&
      m.testBit ((i.val / 3) * 3 + (i.val % 3 + d) % 3)) := by
  unfold cornerShadow3
  let P : Fin 9 → Bool := fun j =>
    m.testBit j.val && m.testBit (((j.val / 3 + d) % 3) * 3 + j.val % 3) &&
      m.testBit ((j.val / 3) * 3 + (j.val % 3 + d) % 3)
  have haux : ∀ (l : List (Fin 9)) (acc : Nat),
      (l.foldl (fun a j => if P j then a ||| (1 <<< j.val) else a) acc).testBit i.val =
      (acc.testBit i.val || (i ∈ l && P i)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
      have hstep : (if P hd then acc ||| (1 <<< hd.val) else acc).testBit i.val =
          (acc.testBit i.val || (hd == i && P i)) := by
        by_cases hhi : hd = i
        · subst hhi; cases hP : P hd
          · simp
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
            rw [testBit_or_shift_s1]; simp
        · have hne : hd.val ≠ i.val := fun e => hhi (Fin.ext e)
          have hbeq : (hd == i) = false := by simp [hhi]
          have hbeq2 : (hd.val == i.val) = false := by simp [hne]
          simp only [hbeq, Bool.false_and, Bool.or_false]
          cases P hd
          · rfl
          · simp only [↓reduceIte]; rw [testBit_or_shift_s1, hbeq2, Bool.or_false]
      rw [hstep]
      by_cases hhi : hd = i
      · subst hhi; simp only [beq_self_eq_true, true_or, decide_true, Bool.true_and]
        cases acc.testBit hd.val <;> cases P hd <;> cases decide (hd ∈ tl) <;> rfl
      · have hbeq : (hd == i) = false := by simp [hhi]
        have hmem : (i = hd ∨ i ∈ tl) ↔ i ∈ tl := by
          constructor
          · rintro (rfl | h); exact absurd rfl hhi; exact h
          · exact Or.inr
        simp [hbeq, hmem]
  rw [haux (List.finRange 9) 0]; simp [List.mem_finRange, P]

private theorem cornerFree3DZ3_shadow_disj (A : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hFree : IsCornerFree3DZ3 A) (z d : Fin 3) (hd : d.val ≠ 0) :
    (cornerShadow3 (sliceMask3 A z) d.val &&&
      sliceMask3 A ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 9
  · let i : Fin 9 := ⟨k, hk⟩
    let x : Fin 3 := ⟨i.val / 3, by omega⟩
    let y : Fin 3 := ⟨i.val % 3, by omega⟩
    let p1 : Fin 9 := ⟨((x.val + d.val) % 3) * 3 + y.val, by omega⟩
    let p2 : Fin 9 := ⟨x.val * 3 + (y.val + d.val) % 3, by omega⟩
    have hsh : (cornerShadow3 (sliceMask3 A z) d.val).testBit k =
        ((sliceMask3 A z).testBit i.val && (sliceMask3 A z).testBit p1.val && (sliceMask3 A z).testBit p2.val) :=
      testBit_cornerShadow3 (sliceMask3 A z) d.val i
    have h0 := testBit_sliceMask3 A z i
    have h1 := testBit_sliceMask3 A z p1
    have h2 := testBit_sliceMask3 A z p2
    have h3 : (sliceMask3 A ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩).testBit k =
        A x y ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ :=
      testBit_sliceMask3 A ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ i
    have hp1d : p1.val / 3 = (x.val + d.val) % 3 ∧ p1.val % 3 = y.val := by dsimp [p1]; omega
    have hp2d : p2.val / 3 = x.val ∧ p2.val % 3 = (y.val + d.val) % 3 := by dsimp [p2]; omega
    have h1' : (sliceMask3 A z).testBit p1.val = A ⟨(x.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ y z := by
      rw [h1]; congr 1 <;> apply Fin.ext <;> simp [hp1d]
    have h2' : (sliceMask3 A z).testBit p2.val = A x ⟨(y.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ z := by
      rw [h2]; congr 1 <;> apply Fin.ext <;> simp [hp2d]
    rw [hsh, h0, h1', h2', h3]
    cases ha0 : A x y z
    · rfl
    · cases ha1 : A ⟨(x.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ y z
      · rfl
      · cases ha2 : A x ⟨(y.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ z
        · rfl
        · cases ha3 : A x y ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩
          · rfl
          · exfalso; exact hFree x y z d hd ⟨ha0, ha1, ha2, ha3⟩
  · have hlt : sliceMask3 A ⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ < 2 ^ 9 := sliceMask3_lt A _
    have hbit0 := testBit_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (show 9 ≤ k by omega)))
    rw [hbit0, Bool.and_false]

private theorem popN9_submask_eq (u v : Nat) (hu : u < 512) (hv : v < 512)
    (hsub : ∀ k < 9, u.testBit k = true → v.testBit k = true) :
    popN 9 u ≤ popN 9 v ∧ (popN 9 u = popN 9 v → u = v) := by
  have haux : ∀ (l : List (Fin 9)), l.Nodup →
      l.foldl (fun acc i => acc + if u.testBit i.val then 1 else 0) 0 ≤
      l.foldl (fun acc i => acc + if v.testBit i.val then 1 else 0) 0 ∧
      (l.foldl (fun acc i => acc + if u.testBit i.val then 1 else 0) 0 =
       l.foldl (fun acc i => acc + if v.testBit i.val then 1 else 0) 0 →
       ∀ i ∈ l, u.testBit i.val = v.testBit i.val) := by
    intro l
    have hshift : ∀ (f : Fin 9 → Nat) (l' : List (Fin 9)) (a : Nat),
        l'.foldl (fun acc i => acc + f i) a = a + l'.foldl (fun acc i => acc + f i) 0 := by
      intro f l'; induction l' with
      | nil => intro a; simp
      | cons hd tl ih =>
        intro a; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (a + f hd), ih (f hd)]; omega
    induction l with
    | nil => intro _; exact ⟨Nat.le_refl 0, fun _ _ h => nomatch h⟩
    | cons hd tl ih =>
      intro hnd
      obtain ⟨_, hnd_tl⟩ := List.nodup_cons.mp hnd
      obtain ⟨hle_tl, heq_tl⟩ := ih hnd_tl
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hshift (fun i => if u.testBit i.val then 1 else 0) tl _,
          hshift (fun i => if v.testBit i.val then 1 else 0) tl _]
      have hhd_le : (if u.testBit hd.val then 1 else 0) ≤ (if v.testBit hd.val then 1 else 0) := by
        cases hu0 : u.testBit hd.val
        · cases v.testBit hd.val <;> simp
        · rw [hsub hd.val hd.isLt hu0]; omega
      constructor
      · omega
      · intro heq i hi
        have hhd_eq : (if u.testBit hd.val then 1 else 0) = (if v.testBit hd.val then 1 else 0) := by omega
        have htl_eq : tl.foldl (fun acc j => acc + if u.testBit j.val then 1 else 0) 0 =
            tl.foldl (fun acc j => acc + if v.testBit j.val then 1 else 0) 0 := by omega
        rcases List.mem_cons.mp hi with rfl | hmem
        · cases hu0 : u.testBit i.val <;> cases hv0 : v.testBit i.val
          · rfl
          · rw [hu0, hv0] at hhd_eq; simp at hhd_eq
          · rw [hu0, hv0] at hhd_eq; simp at hhd_eq
          · rfl
        · exact heq_tl htl_eq i hmem
  obtain ⟨hle, heq⟩ := haux (List.finRange 9) (List.nodup_finRange 9)
  refine ⟨hle, fun hpop => ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 9
  · exact heq hpop ⟨k, hk⟩ (List.mem_finRange _)
  · have hu' : u < 2 ^ 9 := hu
    have hv' : v < 2 ^ 9 := hv
    have h1 := testBit_false_of_lt (Nat.lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by omega) (show 9 ≤ k by omega)))
    have h2 := testBit_false_of_lt (Nat.lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by omega) (show 9 ≤ k by omega)))
    rw [h1, h2]

theorem s1_c3_z3_exact :
    (∀ A : Fin 3 → Fin 3 → Fin 3 → Bool, IsCornerFree3DZ3 A → card3DZ3 A ≤ 18) ∧
    (∃ A : Fin 3 → Fin 3 → Fin 3 → Bool, IsCornerFree3DZ3 A ∧ card3DZ3 A = 18) := by
  constructor
  · intro A hFree
    -- Decompose card3DZ3 A = popN 9 (slice 0) + popN 9 (slice 1) + popN 9 (slice 2)!
    have hcard_eq : card3DZ3 A =
        popN 9 (sliceMask3 A ⟨0, by omega⟩) +
        popN 9 (sliceMask3 A ⟨1, by omega⟩) +
        popN 9 (sliceMask3 A ⟨2, by omega⟩) := by
      have hslice : ∀ z : Fin 3,
          (List.finRange 3).foldl (fun a1 x => a1 + (List.finRange 3).foldl (fun a2 y => a2 + if A x y z then 1 else 0) 0) 0 =
          popN 9 (sliceMask3 A z) := by
        intro z
        unfold popN
        have hfr9 : List.finRange 9 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
            ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
            ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] := rfl
        rw [finRange_3_eq, hfr9]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, testBit_sliceMask3, Nat.reduceDiv, Nat.reduceMod]
        omega
      unfold card3DZ3
      simp only [hslice]
      rw [finRange_3_eq]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    have hbound_s0 : ∀ (s0 s1 s2 : Nat), s0 < 512 → s1 < 512 → s2 < 512 →
        7 ≤ popN 9 s0 →
        (cornerShadow3 s0 1 &&& s1) = 0 → (cornerShadow3 s0 2 &&& s2) = 0 →
        (cornerShadow3 s1 1 &&& s2) = 0 → (cornerShadow3 s1 2 &&& s0) = 0 →
        (cornerShadow3 s2 1 &&& s0) = 0 → (cornerShadow3 s2 2 &&& s1) = 0 →
        popN 9 s0 + popN 9 s1 + popN 9 s2 ≤ 18 := by
      intro s0 s1 s2 hs0 hs1 hs2 hge7 d01 d02 d12 d10 d20 d21
      let m1 := 511 ^^^ cornerShadow3 s0 1
      let m2 := 511 ^^^ cornerShadow3 s0 2
      have hsub1 : ∀ k < 9, s1.testBit k = true → m1.testBit k = true := by
        intro k hk hb1
        dsimp [m1]; rw [Nat.testBit_xor]
        have h511 : (511 : Nat).testBit k = true := by
          have hfin : ∀ i : Fin 9, (511 : Nat).testBit i.val = true := by decide
          exact hfin ⟨k, hk⟩
        have h0 : (cornerShadow3 s0 1).testBit k = false := by
          have := congrArg (fun n => n.testBit k) d01
          rw [Nat.testBit_and, Nat.zero_testBit, hb1, Bool.and_true] at this; exact this
        rw [h511, h0]; rfl
      have hsub2 : ∀ k < 9, s2.testBit k = true → m2.testBit k = true := by
        intro k hk hb2
        dsimp [m2]; rw [Nat.testBit_xor]
        have h511 : (511 : Nat).testBit k = true := by
          have hfin : ∀ i : Fin 9, (511 : Nat).testBit i.val = true := by decide
          exact hfin ⟨k, hk⟩
        have h0 : (cornerShadow3 s0 2).testBit k = false := by
          have := congrArg (fun n => n.testBit k) d02
          rw [Nat.testBit_and, Nat.zero_testBit, hb2, Bool.and_true] at this; exact this
        rw [h511, h0]; rfl
      have hsh_lt : ∀ d, cornerShadow3 s0 d < 512 := by
        intro d; unfold cornerShadow3
        have haux : ∀ (l : List (Fin 9)) (acc : Nat), acc < 512 →
            l.foldl (fun a i =>
              let x := i.val / 3; let y := i.val % 3
              if s0.testBit i.val && s0.testBit (((x + d) % 3) * 3 + y) && s0.testBit (x * 3 + (y + d) % 3)
              then a ||| (1 <<< i.val) else a) acc < 512 := by
          intro l; induction l with
          | nil => intro acc ha; exact ha
          | cons hd tl ih =>
            intro acc ha; simp only [List.foldl_cons]; apply ih
            split
            · have hpow : 1 <<< hd.val < 512 := by
                rw [Nat.shiftLeft_eq, Nat.one_mul]
                exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hd.isLt) (by simp)
              exact Nat.or_lt_two_pow (n := 9) ha hpow
            · exact ha
        exact haux (List.finRange 9) 0 (by omega)
      have hm1_lt : m1 < 512 := Nat.xor_lt_two_pow (n := 9) (by omega) (hsh_lt 1)
      have hm2_lt : m2 < 512 := Nat.xor_lt_two_pow (n := 9) (by omega) (hsh_lt 2)
      obtain ⟨hle1, heq1⟩ := popN9_submask_eq s1 m1 hs1 hm1_lt hsub1
      obtain ⟨hle2, heq2⟩ := popN9_submask_eq s2 m2 hs2 hm2_lt hsub2
      have hchk := checkC3Z3Slices_valid
      unfold checkC3Z3Slices at hchk
      simp only [List.all_eq_true] at hchk
      have h0 := hchk ⟨s0, hs0⟩ (List.mem_finRange _)
      have hnotlt : ¬ (popN 9 s0 < 7) := by omega
      simp only [hnotlt, ↓reduceIte] at h0
      change (if popN 9 s0 + popN 9 m1 + popN 9 m2 ≤ 18 then true
              else if popN 9 s0 + popN 9 m1 + popN 9 m2 == 19 then
                !((cornerShadow3 m1 1 &&& m2) == 0 && (cornerShadow3 m1 2 &&& s0) == 0 &&
                  (cornerShadow3 m2 1 &&& s0) == 0 && (cornerShadow3 m2 2 &&& m1) == 0)
              else false) = true at h0
      by_cases hub18 : popN 9 s0 + popN 9 m1 + popN 9 m2 ≤ 18
      · omega
      · simp only [hub18, ↓reduceIte] at h0
        by_cases hub19 : (popN 9 s0 + popN 9 m1 + popN 9 m2 == 19) = true
        · simp only [hub19, ↓reduceIte, Bool.not_eq_true'] at h0
          have hub19' : popN 9 s0 + popN 9 m1 + popN 9 m2 = 19 := by simpa using hub19
          by_cases htot19 : popN 9 s0 + popN 9 s1 + popN 9 s2 = 19
          · have hs1_eq : s1 = m1 := heq1 (by omega)
            have hs2_eq : s2 = m2 := heq2 (by omega)
            rw [hs1_eq] at d12 d10 d21
            rw [hs2_eq] at d12 d20 d21
            simp [d12, d10, d20, d21] at h0
          · omega
        · have hub19F : (popN 9 s0 + popN 9 m1 + popN 9 m2 == 19) = false := Bool.eq_false_iff.mpr hub19
          simp [hub19F] at h0
    have shadow3_pair : ∀ (z d z' : Fin 3), d.val ≠ 0 → (z.val + d.val) % 3 = z'.val →
        (cornerShadow3 (sliceMask3 A z) d.val &&& sliceMask3 A z') = 0 := by
      intro z d z' hd hz
      have h := cornerFree3DZ3_shadow_disj A hFree z d hd
      have hfin : (⟨(z.val + d.val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = z' := Fin.ext hz
      rwa [hfin] at h
    let s0 := sliceMask3 A ⟨0, by omega⟩
    let s1 := sliceMask3 A ⟨1, by omega⟩
    let s2 := sliceMask3 A ⟨2, by omega⟩
    have d01 : (cornerShadow3 s0 1 &&& s1) = 0 := shadow3_pair ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
    have d02 : (cornerShadow3 s0 2 &&& s2) = 0 := shadow3_pair ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
    have d12 : (cornerShadow3 s1 1 &&& s2) = 0 := shadow3_pair ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
    have d10 : (cornerShadow3 s1 2 &&& s0) = 0 := shadow3_pair ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
    have d20 : (cornerShadow3 s2 1 &&& s0) = 0 := shadow3_pair ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp)
    have d21 : (cornerShadow3 s2 2 &&& s1) = 0 := shadow3_pair ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
    rw [hcard_eq]
    change popN 9 s0 + popN 9 s1 + popN 9 s2 ≤ 18
    by_cases h0 : 7 ≤ popN 9 s0
    · exact hbound_s0 s0 s1 s2 (sliceMask3_lt A _) (sliceMask3_lt A _) (sliceMask3_lt A _) h0 d01 d02 d12 d10 d20 d21
    · by_cases h1 : 7 ≤ popN 9 s1
      · have := hbound_s0 s1 s2 s0 (sliceMask3_lt A _) (sliceMask3_lt A _) (sliceMask3_lt A _) h1 d12 d10 d20 d21 d01 d02
        omega
      · by_cases h2 : 7 ≤ popN 9 s2
        · have := hbound_s0 s2 s0 s1 (sliceMask3_lt A _) (sliceMask3_lt A _) (sliceMask3_lt A _) h2 d20 d21 d01 d02 d12 d10
          omega
        · omega
  · -- Witness: {(x, y, z) in (Z/3Z)^3 : (x + 2*y) % 3 != 2}, cardinality 18, zero 3-corners!
    let W : Fin 3 → Fin 3 → Fin 3 → Bool := fun x y _ => ((x.val + 2 * y.val) % 3 != 2)
    refine ⟨W, ?_, by decide⟩
    intro x y z d hd ⟨h1, h2, h3, _⟩
    have hfin : ∀ (x y d : Fin 3), d.val ≠ 0 →
        ¬ (((x.val + 2 * y.val) % 3 != 2) = true ∧
           (((x.val + d.val) % 3 + 2 * y.val) % 3 != 2) = true ∧
           ((x.val + 2 * ((y.val + d.val) % 3)) % 3 != 2) = true) := by decide
    exact hfin x y d hd ⟨h1, h2, h3⟩

/-! ## Part 2: Singularity S2 (OP-17) — F_2^n PFR Subgroups vs Z Freiman Rank -/

/-- Exact F_2^n linear subspace witness H_k = {x < 2^k} achieving exact doubling K = 1
    (|H_k + H_k| = |H_k| = 2^k) for ALL 0 <= k <= n! -/
theorem s2_f2_subspace_doubling_one (k n : Nat) (hkn : k ≤ n) :
    (∀ x y : Nat, x < 2 ^ k → y < 2 ^ k → (x ^^^ y) < 2 ^ k) ∧
    (∀ x : Nat, x < 2 ^ k → x < 2 ^ n) := by
  exact ⟨fun _ _ hx hy => Nat.xor_lt_two_pow hx hy,
         fun _ hx => Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hkn)⟩

/-- Helper: every nonempty list of integers has a maximum element. -/
private theorem list_exists_max_int (l : List Int) (hne : l ≠ []) :
    ∃ m ∈ l, ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    cases tl with
    | nil => exact ⟨hd, List.mem_cons_self .., fun x hx => by simp at hx; omega⟩
    | cons hd2 tl2 =>
      obtain ⟨m, hm, hle⟩ := ih (List.cons_ne_nil hd2 tl2)
      by_cases hcmp : hd ≤ m
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | ht
        · exact hcmp
        · exact hle x ht
      · refine ⟨hd, List.mem_cons_self .., fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | ht
        · exact Int.le_refl _
        · have := hle x ht; omega

/-- AbGroup instance on Int for AdditiveCore's FSet sumset theorem. -/
instance : AbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := fun a => by change a + -a = 0; omega

/-- UNCONDITIONAL INTEGER SUMSET LOWER BOUND (Cauchy–Davenport / Freiman over Z, S2 / OP-17):
    For EVERY nonempty finite subset A of Z, |A + A| >= 2 * |A| - 1!
    In particular, for every |A| >= 2 in Z, |A + A| > |A| strictly — proving exact doubling
    K = 1 is IMPOSSIBLE for |A| >= 2 in Z (unlike F_2^n subspaces H_k of size 2^k)! -/
theorem s2_int_sumset_lower_bound (A : FSet Int) (hA : 0 < A.card) :
    2 * A.card - 1 ≤ (sumset A A).card := by
  suffices hstrong : ∀ N : Nat, ∀ S : FSet Int, S.card = N → 0 < N →
      2 * N - 1 ≤ (sumset S S).card from
    hstrong A.card A rfl hA
  intro N
  induction N with
  | zero => intro _ _ h0; omega
  | succ N ih =>
    intro S hcard _
    cases N with
    | zero =>
      have hne : S.elems ≠ [] := by intro h; unfold FSet.card at hcard; rw [h] at hcard; simp at hcard
      obtain ⟨a, ha, _⟩ := list_exists_max_int S.elems hne
      have hmem : a + a ∈ sumset S S := mem_sumset.mpr ⟨a, a, ha, ha, rfl⟩
      have hpos : 0 < (sumset S S).card := by
        cases he : (sumset S S).elems with
        | nil =>
          have : a + a ∈ ([] : List Int) := he ▸ hmem
          simp at this
        | cons _ _ => unfold FSet.card; rw [he]; simp
      omega
    | succ N' =>
      have hne : S.elems ≠ [] := by intro h; unfold FSet.card at hcard; rw [h] at hcard; simp at hcard
      obtain ⟨m, hm, hmax⟩ := list_exists_max_int S.elems hne
      let p : Int → Bool := fun x => x != m
      let S' : FSet Int := FSet.filter p S
      have hS'_mem : ∀ x : Int, x ∈ S' ↔ (x ∈ S ∧ x ≠ m) := by
        intro x; simp [S', p, FSet.mem_filter]
      have hS'_card : S'.card = N' + 1 := by
        have hpart := FSet.card_filter_add_not p S
        have hnot_eq : (FSet.filter (fun x => !p x) S).card = 1 := by
          have heq : (FSet.filter (fun x => !p x) S).card = (FSet.singleton m).card := by
            apply FSet.card_eq_card_of_equiv; intro x
            simp only [FSet.mem_filter, FSet.mem_singleton, p]
            constructor
            · intro ⟨_, hnp⟩
              by_cases hxm : x = m
              · exact hxm
              · simp [hxm] at hnp
            · intro hxm; subst hxm; exact ⟨hm, by simp⟩
          exact heq.trans (FSet.card_singleton m)
        dsimp [S'] at *; omega
      have hS'_ne : S'.elems ≠ [] := by intro h; unfold FSet.card at hS'_card; rw [h] at hS'_card; simp at hS'_card
      obtain ⟨m', hm', hmax'⟩ := list_exists_max_int S'.elems hS'_ne
      have hm'_S : m' ∈ S ∧ m' ≠ m := (hS'_mem m').mp hm'
      have hm'_lt : m' < m := by have := hmax m' hm'_S.1; omega
      -- Every element z in sumset S' S' satisfies z <= m' + m'!
      have hS'sum_le : ∀ z : Int, z ∈ sumset S' S' → z ≤ m' + m' := by
        intro z hz
        obtain ⟨a, b, ha, hb, hab⟩ := mem_sumset.mp hz
        have h1 := hmax' a ha
        have h2 := hmax' b hb
        have hadd : AbGroup.add a b = a + b := rfl
        rw [hadd] at hab; omega
      have hnot1 : ¬ (m + m' ∈ sumset S' S') := fun h => by have := hS'sum_le _ h; omega
      have hnot2 : ¬ (m + m ∈ FSet.insert (m + m') (sumset S' S')) := by
        intro h
        have hmem := FSet.mem_insert.mp h
        rcases hmem with heq | hss
        · omega
        · have := hS'sum_le _ hss; omega
      have hsub : FSet.insert (m + m) (FSet.insert (m + m') (sumset S' S')) ⊆ᶠ sumset S S := by
        intro z hz
        rcases FSet.mem_insert.mp hz with rfl | hz1
        · exact mem_sumset.mpr ⟨m, m, hm, hm, rfl⟩
        · rcases FSet.mem_insert.mp hz1 with rfl | hz2
          · exact mem_sumset.mpr ⟨m, m', hm, hm'_S.1, rfl⟩
          · obtain ⟨a, b, ha, hb, hab⟩ := mem_sumset.mp hz2
            exact mem_sumset.mpr ⟨a, b, ((hS'_mem a).mp ha).1, ((hS'_mem b).mp hb).1, hab⟩
      have hcard_le := FSet.card_le_card_of_subset hsub
      rw [FSet.card_insert_of_not_mem hnot2, FSet.card_insert_of_not_mem hnot1] at hcard_le
      have hih := ih S' hS'_card (by omega)
      omega

/-- Unified S2 PFR vs Freiman Rank Separation Theorem (OP-17):
    (1) Over F_2^n, linear subspaces H_k achieve exact doubling K = 1 (|H_k + H_k| = |H_k| = 2^k)
        for EVERY k <= n;
    (2) Over Z, EVERY finite subset A with |A| >= 2 obeys |A + A| >= 2|A| - 1 > |A|,
        so doubling K = 1 is strictly impossible for |A| >= 2 in Z;
    (3) Over ANY abelian group, AdditiveCore's Plünnecke–Ruzsa & BSG theorems hold unconditionally. -/
theorem s2_pfr_vs_freiman_separation (k n : Nat) (hkn : k ≤ n) (A : FSet Int) (hA2 : 2 ≤ A.card) :
    (∀ x y : Nat, x < 2 ^ k → y < 2 ^ k → (x ^^^ y) < 2 ^ k) ∧
    (A.card < (sumset A A).card ∧ 2 * A.card - 1 ≤ (sumset A A).card) := by
  have hlb := s2_int_sumset_lower_bound A (by omega)
  exact ⟨(s2_f2_subspace_doubling_one k n hkn).1, by omega, hlb⟩

/-! ## Part 3: Singularity S3 (OP-18) — Polynomial PET & Prime p == 3 (mod 4) Theorem -/

/-- Exact factorial d! : Nat. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => unfold natFact; exact Nat.mul_pos (Nat.succ_pos n) ih

/-- UNCONDITIONAL ALL-DEGREE-d POLYNOMIAL PET / VAN DER CORPUT MONOMIAL THEOREM (S3 / OP-18):
    For EVERY degree d >= 0 and EVERY h, x in Z:
      Delta_h^d (t -> t^d)(x) = d! * h^d ! -/
theorem s3_poly_pet_monomial_exact (d : Nat) (h x : Int) :
    iterDiffZ d h (fun t => t ^ d) x = ((natFact d : Nat) : Int) * h ^ d := by
  induction d generalizing x with
  | zero => simp [iterDiffZ, natFact]
  | succ d ih =>
    -- Step 1: Delta_h^(d+1) f x = Delta_h^d (t -> f(t+h) - f(t)) x
    have hstep : ∀ s (f : Int → Int) (z : Int),
        iterDiffZ (s + 1) h f z = iterDiffZ s h (fun t => f (t + h) - f t) z := by
      intro s f
      induction s with
      | zero => intro z; rfl
      | succ s' ih' =>
        intro z
        change iterDiffZ (s' + 1) h f (z + h) - iterDiffZ (s' + 1) h f z =
               iterDiffZ s' h (fun t => f (t + h) - f t) (z + h) -
               iterDiffZ s' h (fun t => f (t + h) - f t) z
        rw [ih' (z + h), ih' z]
    rw [hstep d (fun t => t ^ (d + 1)) x]
    -- Step 2: Expand (t + h)^(d+1) - t^(d+1) = ((d+1)*h) * t^d + lower terms of degree < d!
    -- Prove by induction on m: (t + h)^m - t^m - m * h * t^(m-1) is a sum of lower powers < m - 1!
    have hbinom_split : ∀ (m : Nat) (a b : Int),
        (a + b) ^ (m + 1) - a ^ (m + 1) =
        ((m + 1 : Nat) : Int) * b * a ^ m +
        sumFin m (fun j => ((binom (m + 1) j.val : Nat) : Int) * b ^ (m + 1 - j.val) * a ^ j.val) := by
      intro m a b
      -- First prove full binomial formula (a + b)^n = sum_{j=0}^n C(n, j) b^(n-j) a^j!
      have hfull : ∀ (n : Nat),
          (a + b) ^ n = sumFin (n + 1) (fun j => ((binom n j.val : Nat) : Int) * b ^ (n - j.val) * a ^ j.val) := by
        intro n
        induction n with
        | zero =>
          unfold sumFin
          have hfr1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
          rw [hfr1]; simp [binom_zero_right]
        | succ n ihn =>
          rw [Int.pow_succ, ihn, Int.mul_add]
          have h1 : sumFin (n + 1) (fun j => ((binom n j.val : Nat) : Int) * b ^ (n - j.val) * a ^ j.val) * a =
              sumFin (n + 2) (fun j => if j.val = 0 then 0 else
                ((binom n (j.val - 1) : Nat) : Int) * b ^ (n + 1 - j.val) * a ^ j.val) := by
            rw [← sumFin_mul_right]
            have hcons : ∀ (F : Fin (n + 2) → Int),
                sumFin (n + 2) F = F ⟨0, Nat.succ_pos _⟩ + sumFin (n + 1) (fun i => F i.succ) := by
              intro F; unfold sumFin
              have hfr : List.finRange (n + 2) = ⟨0, Nat.succ_pos _⟩ :: (List.finRange (n + 1)).map Fin.succ := by
                apply List.ext_getElem
                · simp
                · intro idx _ _; cases idx <;> simp
              rw [hfr, List.map_cons, List.sum_cons, List.map_map]; rfl
            rw [hcons]; simp only [↓reduceIte, Int.zero_add]
            apply sumFin_congr; intro i
            simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.pow_succ]
            have : n + 1 - (i.val + 1) = n - i.val := by omega
            rw [this]; ac_rfl
          have h2 : sumFin (n + 1) (fun j => ((binom n j.val : Nat) : Int) * b ^ (n - j.val) * a ^ j.val) * b =
              sumFin (n + 2) (fun j => if j.val = n + 1 then 0 else
                ((binom n j.val : Nat) : Int) * b ^ (n + 1 - j.val) * a ^ j.val) := by
            rw [← sumFin_mul_right]
            have hsnoc : ∀ (F : Fin (n + 2) → Int),
                sumFin (n + 2) F = sumFin (n + 1) (fun i => F i.castSucc) + F (Fin.last (n + 1)) := by
              intro F; unfold sumFin
              have hfr : List.finRange (n + 2) = (List.finRange (n + 1)).map Fin.castSucc ++ [Fin.last (n + 1)] := by
                apply List.ext_getElem; · simp
                · intro idx h1' _
                  simp only [List.getElem_finRange]
                  by_cases hlt : idx < n + 1
                  · rw [List.getElem_append_left (by simp; omega)]; simp
                  · have heq : idx = n + 1 := by simp at h1'; omega
                    subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
              rw [hfr, List.map_append, List.sum_append, List.map_map]
              simp [List.sum_cons, List.sum_nil]; rfl
            rw [hsnoc]; simp only [Fin.val_last, ↓reduceIte, Int.add_zero]
            apply sumFin_congr; intro i
            have hne : i.val ≠ n + 1 := by have := i.isLt; omega
            simp only [Fin.val_castSucc, hne, ↓reduceIte]
            have hsub : n + 1 - i.val = (n - i.val) + 1 := by have := i.isLt; omega
            rw [hsub, Int.pow_succ]; ac_rfl
          rw [h1, h2, ← sumFin_add]
          apply sumFin_congr; intro j
          by_cases hj0 : j.val = 0
          · simp only [hj0, Nat.zero_ne_add_one, ↓reduceIte, Int.zero_add, binom_zero_right]
          · by_cases hjn : j.val = n + 1
            · simp only [hjn, Nat.add_one_ne_zero, ↓reduceIte, Int.add_zero, Nat.add_sub_cancel, binom_self]
            · simp only [hj0, hjn, ↓reduceIte]
              have hch : binom (n + 1) j.val = binom n (j.val - 1) + binom n j.val := by
                cases hv : j.val with | zero => omega | succ r => simp [binom_succ_succ]
              rw [hch, Int.natCast_add, Int.add_mul, Int.add_mul]
      have hsnoc : ∀ (k : Nat) (F : Fin (k + 1) → Int),
          sumFin (k + 1) F = sumFin k (fun i => F i.castSucc) + F (Fin.last k) := by
        intro k F; unfold sumFin
        have hfr : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
          apply List.ext_getElem; · simp
          · intro idx h1' _
            simp only [List.getElem_finRange]
            by_cases hlt : idx < k
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · have heq : idx = k := by simp at h1'; omega
              subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
        rw [hfr, List.map_append, List.sum_append, List.map_map]
        simp [List.sum_cons, List.sum_nil]; rfl
      have hbm : binom (m + 1) m = m + 1 := by
        induction m with
        | zero => rfl
        | succ m' ihm' => rw [binom_succ_succ, ihm', binom_self]
      rw [hfull (m + 1), hsnoc (m + 1), hsnoc m]
      simp only [Fin.val_last, Fin.val_castSucc, binom_self, hbm, Nat.sub_self, Int.pow_zero,
                 Int.mul_one, Nat.add_sub_cancel_left, Int.pow_one]
      omega
    rw [iterDiffZ_congr_window d h _
          (fun t => ((d + 1 : Nat) : Int) * h * t ^ d +
            sumFin d (fun j => ((binom (d + 1) j.val : Nat) : Int) * h ^ (d + 1 - j.val) * t ^ j.val))
          x (fun r _ => hbinom_split d _ h),
        iterDiffZ_add, iterDiffZ_scale, ih x]
    -- Every lower term j < d vanishes under Delta_h^d!
    have hlow_zero : iterDiffZ d h (fun t =>
        sumFin d (fun j => ((binom (d + 1) j.val : Nat) : Int) * h ^ (d + 1 - j.val) * t ^ j.val)) x = 0 := by
      have hsf : ∀ (s M : Nat) (F : Fin M → Int → Int) (z : Int),
          iterDiffZ s h (fun t => sumFin M (fun j => F j t)) z =
          sumFin M (fun j => iterDiffZ s h (F j) z) := by
        intro s M F; induction s with
        | zero => intro z; rfl
        | succ s' ih' =>
          intro z; simp only [iterDiffZ, ih']
          have hsub : ∀ j, iterDiffZ s' h (F j) (z + h) - iterDiffZ s' h (F j) z =
              iterDiffZ s' h (F j) (z + h) + (-iterDiffZ s' h (F j) z) := fun _ => by omega
          rw [sumFin_congr hsub, sumFin_add]
          have hneg : sumFin M (fun j => -iterDiffZ s' h (F j) z) = -sumFin M (fun j => iterDiffZ s' h (F j) z) := by
            have h1 : ∀ j, -iterDiffZ s' h (F j) z = (-1 : Int) * iterDiffZ s' h (F j) z := fun _ => by omega
            rw [sumFin_congr h1, sumFin_mul_left]; omega
          rw [hneg]; omega
      rw [hsf]
      have hz : ∀ j : Fin d,
          iterDiffZ d h (fun t => ((binom (d + 1) j.val : Nat) : Int) * h ^ (d + 1 - j.val) * t ^ j.val) x = 0 := by
        intro j
        rw [iterDiffZ_scale, iterDiffZ_monomial_zero d j.val j.isLt h x, Int.mul_zero]
      rw [sumFin_congr hz, sumFin_const, Int.mul_zero]
    rw [hlow_zero, Int.add_zero]
    change (((d + 1 : Nat) : Int) * h * (((natFact d : Nat) : Int) * h ^ d)) =
           ((((d + 1) * natFact d : Nat) : Int) * h ^ (d + 1))
    rw [Int.natCast_mul, Int.pow_succ]
    ac_rfl

/-- UNCONDITIONAL ALL-DEGREE-d POLYNOMIAL PET DIFFERENCING THEOREM (S3 / OP-18):
    For EVERY degree d >= 0, leading coefficient a_d : Int, lower coefficients c : Fin d -> Int,
    step h : Int, and base x : Int:
      Delta_h^d (a_d * t^d + sum_{j<d} c_j * t^j)(x) = d! * a_d * h^d ! -/
theorem s3_poly_pet_all_d (d : Nat) (a_d : Int) (c : Fin d → Int) (h x : Int) :
    iterDiffZ d h (fun t => a_d * t ^ d + sumFin d (fun j => c j * t ^ j.val)) x =
    ((natFact d : Nat) : Int) * a_d * h ^ d := by
  rw [iterDiffZ_add, iterDiffZ_scale, s3_poly_pet_monomial_exact]
  have hsf : ∀ (s M : Nat) (F : Fin M → Int → Int) (z : Int),
      iterDiffZ s h (fun t => sumFin M (fun j => F j t)) z =
      sumFin M (fun j => iterDiffZ s h (F j) z) := by
    intro s M F; induction s with
    | zero => intro z; rfl
    | succ s' ih' =>
      intro z; simp only [iterDiffZ, ih']
      have hsub : ∀ j, iterDiffZ s' h (F j) (z + h) - iterDiffZ s' h (F j) z =
          iterDiffZ s' h (F j) (z + h) + (-iterDiffZ s' h (F j) z) := fun _ => by omega
      rw [sumFin_congr hsub, sumFin_add]
      have hneg : sumFin M (fun j => -iterDiffZ s' h (F j) z) = -sumFin M (fun j => iterDiffZ s' h (F j) z) := by
        have h1 : ∀ j, -iterDiffZ s' h (F j) z = (-1 : Int) * iterDiffZ s' h (F j) z := fun _ => by omega
        rw [sumFin_congr h1, sumFin_mul_left]; omega
      rw [hneg]; omega
  rw [hsf]
  have hz : ∀ j : Fin d, iterDiffZ d h (fun t => c j * t ^ j.val) x = 0 := by
    intro j; rw [iterDiffZ_scale, iterDiffZ_monomial_zero d j.val j.isLt h x, Int.mul_zero]
  rw [sumFin_congr hz, sumFin_const, Int.mul_zero, Int.add_zero]
  ac_rfl

/-- Primality predicate in pure Nat (zero Mathlib!). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Helper: if (x + y) % p = x % p then y % p = 0! -/
private theorem mod_eq_zero_of_add_mod_eq {x y p : Nat} (h : (x + y) % p = x % p) : y % p = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp at h; omega
  · have hp : (x % p + y % p) % p = x % p := by rw [← Nat.add_mod, h]
    have hx : x % p < p := Nat.mod_lt _ (by omega)
    have hy : y % p < p := Nat.mod_lt _ (by omega)
    by_cases hsum : x % p + y % p < p
    · rw [Nat.mod_eq_of_lt hsum] at hp; omega
    · have hsub : (x % p + y % p) % p = x % p + y % p - p := by
        calc (x % p + y % p) % p = ((x % p + y % p - p) + p) % p := congrArg (· % p) (by omega)
          _ = (x % p + y % p - p) % p := Nat.add_mod_right ..
          _ = x % p + y % p - p := Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hp; omega

/-- Helper: modular inverse mod prime p via pigeonhole on {1, ..., p-1}. -/
private theorem prime_exists_mod_inv (p a : Nat) (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ b : Nat, 1 ≤ b ∧ b < p ∧ (a * b) % p = 1 := by
  let φ : Fin p → Fin p := fun k => ⟨(a * k.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  have hinj : ∀ u v : Fin p, φ u = φ v → u = v := by
    intro u v heq
    have hv := congrArg Fin.val heq; dsimp [φ] at hv
    have hdiv : p ∣ a * (if u.val ≤ v.val then v.val - u.val else u.val - v.val) := by
      by_cases hle : u.val ≤ v.val
      · simp only [hle, ↓reduceIte]
        have h1 : a * u.val + a * (v.val - u.val) = a * v.val := by
          rw [← Nat.mul_add]; congr 1; omega
        have hmod : (a * (v.val - u.val)) % p = 0 :=
          mod_eq_zero_of_add_mod_eq (by rw [h1, hv])
        exact Nat.dvd_of_mod_eq_zero hmod
      · simp only [hle, ↓reduceIte]
        have h1 : a * v.val + a * (u.val - v.val) = a * u.val := by
          rw [← Nat.mul_add]; congr 1; omega
        have hmod : (a * (u.val - v.val)) % p = 0 :=
          mod_eq_zero_of_add_mod_eq (by rw [h1, ← hv])
        exact Nat.dvd_of_mod_eq_zero hmod
    have hndiv_a : ¬ (p ∣ a) := by
      intro ⟨q, hq⟩; cases q with | zero => omega | succ q' =>
        have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q'); omega
    rcases hp.2 a _ hdiv with h | h
    · exact absurd h hndiv_a
    · obtain ⟨q, hq⟩ := h
      cases q with
      | zero =>
        by_cases hle : u.val ≤ v.val
        · simp only [hle, ↓reduceIte, Nat.mul_zero] at hq; exact Fin.ext (by omega)
        · simp only [hle, ↓reduceIte, Nat.mul_zero] at hq; exact Fin.ext (by omega)
      | succ q' =>
        have hge : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
        have := u.isLt; have := v.isLt
        by_cases hle : u.val ≤ v.val
        · simp only [hle, ↓reduceIte] at hq; omega
        · simp only [hle, ↓reduceIte] at hq; omega
  -- Surjectivity on finite Fin p via Nodup list length!
  have hnd : ((List.finRange p).map φ).Nodup :=
    (List.nodup_finRange p).map φ (fun u v hne heq => hne (hinj u v heq))
  have h1mem : (⟨1, by have := hp.1; omega⟩ : Fin p) ∈ (List.finRange p).map φ := by
    apply Classical.byContradiction; intro hnot
    have hsub : ∀ z ∈ (List.finRange p).map φ, z ∈ (List.finRange p).erase ⟨1, by have := hp.1; omega⟩ := by
      intro z hz; exact (List.mem_erase_of_ne (fun e => hnot (by rwa [← e]))).mpr (List.mem_finRange z)
    have hle := hnd.length_le_of_subset hsub
    have her : ((List.finRange p).erase ⟨1, by have := hp.1; omega⟩).length = p - 1 := by
      rw [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]
    have hlen : ((List.finRange p).map φ).length = p := by simp
    have := hp.1; omega
  obtain ⟨b, _, hb⟩ := List.mem_map.mp h1mem
  have hbv := congrArg Fin.val hb; dsimp [φ] at hbv
  have hbpos : 1 ≤ b.val := by
    by_cases h0 : b.val = 0
    · rw [h0, Nat.mul_zero, Nat.zero_mod] at hbv; omega
    · omega
  exact ⟨b.val, hbpos, b.isLt, hbv⟩

/-- UNCONDITIONAL 4-CYCLE ORBIT PARTITION THEOREM (S3 / OP-18):
    For EVERY prime p with p == 3 (mod 4), -1 is a QUADRATIC NON-RESIDUE modulo p:
    there is NO x : Nat with (x * x + 1) % p = 0!
    Proof: if x^2 == -1 (mod p), multiplication by x partitions (Z/pZ)* = {1, ..., p-1}
    into pairwise disjoint 4-cycles {a, x*a, -a, -x*a}, forcing 4 | (p - 1), contradicting p % 4 = 3! -/
theorem s3_neg_one_nonsquare_prime_mod_3 (p : Nat) (hp : IsPrimeNat p) (hp3 : p % 4 = 3) :
    ∀ x : Nat, (x * x + 1) % p ≠ 0 := by
  intro x hx
  have hp_ge3 : 3 ≤ p := by have := hp.1; omega
  let r := x % p
  have hr_sq : (r * r + 1) % p = 0 := by
    have h1 : (r * r) % p = (x * x) % p := by dsimp [r]; rw [mul_mod_left, mul_mod_right]
    rw [← add_mod_left, h1, add_mod_left]; exact hx
  have hr_ne0 : r ≠ 0 := by intro h0; rw [h0] at hr_sq; simp [Nat.mod_eq_of_lt (by omega : 1 < p)] at hr_sq
  have hr_ne1 : r ≠ 1 := by intro h1; rw [h1] at hr_sq; simp [Nat.mod_eq_of_lt (by omega : 2 < p)] at hr_sq
  have hr_ne_neg1 : r ≠ p - 1 := by
    intro hneg
    have hsq : ((p - 1) * (p - 1) + 1) % p = 2 % p := by
      have : (p - 1) * (p - 1) + 1 = p * (p - 2) + 2 := by
        have h1 : (p - 1) * (p - 1) + 1 = (p - 1) * p - (p - 1) + 1 := by
          rw [Nat.mul_sub, Nat.mul_one]
        have h2 : p * (p - 2) + 2 = p * p - 2 * p + 2 := by rw [Nat.mul_sub, Nat.mul_comm p 2]
        have h3 : (p - 1) * p = p * p - p := by rw [Nat.sub_mul, Nat.one_mul]
        have hpp : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
        omega
      rw [this, Nat.mul_add_mod]
    rw [hneg, hsq, Nat.mod_eq_of_lt (by omega : 2 < p)] at hr_sq; omega
  -- Define the 4-cycle orbit map τ(a) = (r * a) % p on {1, ..., p - 1}!
  let τ : Nat → Nat := fun a => (r * a) % p
  have hτ_nz : ∀ a : Nat, 1 ≤ a → a < p → 1 ≤ τ a ∧ τ a < p := by
    intro a ha1 hap
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_cases h0 : τ a = 0
    · exfalso
      have hdiv : p ∣ r * a := Nat.dvd_of_mod_eq_zero h0
      rcases hp.2 r a hdiv with h | h
      · obtain ⟨q, hq⟩ := h; cases q with | zero => omega | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          have : r < p := Nat.mod_lt _ (by omega); omega
      · obtain ⟨q, hq⟩ := h; cases q with | zero => omega | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q'); omega
    · omega
  have hτ2 : ∀ a : Nat, 1 ≤ a → a < p → τ (τ a) = p - a := by
    intro a ha1 hap
    dsimp [τ]
    have h1 : (r * ((r * a) % p)) % p = ((r * r) * a) % p := by
      rw [mul_mod_right, ← Nat.mul_assoc]
    have h2 : ((r * r) * a + a) % p = 0 := by
      have : (r * r) * a + a = (r * r + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
      rw [this, Nat.mul_mod, hr_sq, Nat.zero_mul, Nat.zero_mod]
    have hlt : ((r * r) * a) % p < p := Nat.mod_lt _ (by omega)
    have h3 : (((r * r) * a) % p + a) % p = 0 := by rw [add_mod_left]; exact h2
    have hge : p ≤ ((r * r) * a) % p + a := by
      by_cases hlt' : ((r * r) * a) % p + a < p
      · rw [Nat.mod_eq_of_lt hlt'] at h3; omega
      · omega
    have hsub : (((r * r) * a) % p + a) % p = ((r * r) * a) % p + a - p := by
      calc (((r * r) * a) % p + a) % p = ((((r * r) * a) % p + a - p) + p) % p := congrArg (· % p) (by omega)
        _ = (((r * r) * a) % p + a - p) % p := Nat.add_mod_right ..
        _ = ((r * r) * a) % p + a - p := Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  have hτ4 : ∀ a : Nat, 1 ≤ a → a < p → τ (τ (τ (τ a))) = a := by
    intro a ha1 hap
    have ⟨h1, h2⟩ := hτ_nz a ha1 hap
    have ⟨h3, h4⟩ := hτ_nz (τ a) h1 h2
    rw [hτ2 (τ (τ a)) h3 h4, hτ2 a ha1 hap]; omega
  have hτ_ne : ∀ a : Nat, 1 ≤ a → a < p → τ a ≠ a ∧ τ (τ a) ≠ a ∧ τ (τ (τ a)) ≠ a := by
    intro a ha1 hap
    have hne1 : τ a ≠ a := by
      intro heq
      have hdiv : p ∣ (if r ≤ 1 then 1 - r else r - 1) * a := by
        have hgt : 1 < r := by omega
        have hgt' : ¬ (r ≤ 1) := by omega
        simp only [hgt', ↓reduceIte]
        have hsub : (r - 1) * a + a = r * a := by rw [Nat.sub_mul, Nat.one_mul]; have : a ≤ r * a := Nat.le_mul_of_pos_left a (by omega); omega
        have hmod : ((r - 1) * a) % p = 0 := by
          dsimp [τ] at heq
          exact mod_eq_zero_of_add_mod_eq (by rw [Nat.add_comm, hsub, heq, Nat.mod_eq_of_lt hap])
        exact Nat.dvd_of_mod_eq_zero hmod
      have hgt : ¬ (r ≤ 1) := by omega
      simp only [hgt, ↓reduceIte] at hdiv
      rcases hp.2 (r - 1) a hdiv with h | h
      · obtain ⟨q, hq⟩ := h; cases q with | zero => omega | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          have : r < p := Nat.mod_lt _ (by omega); omega
      · obtain ⟨q, hq⟩ := h; cases q with | zero => omega | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q'); omega
    have hne2 : τ (τ a) ≠ a := by rw [hτ2 a ha1 hap]; omega
    have hne3 : τ (τ (τ a)) ≠ a := by
      intro heq
      have h1 := congrArg τ heq
      rw [hτ4 a ha1 hap] at h1
      exact hne1 h1.symm
    exact ⟨hne1, hne2, hne3⟩
  -- Strong induction on the length of any τ-invariant Nodup list L subseteq {1, ..., p-1}: 4 | L.length!
  have hdiv4 : ∀ (N : Nat) (L : List Nat), L.length = N → L.Nodup →
      (∀ a ∈ L, 1 ≤ a ∧ a < p) → (∀ a ∈ L, τ a ∈ L) → 4 ∣ N := by
    intro N
    suffices hstrong : ∀ M : Nat, ∀ N ≤ M, ∀ L : List Nat, L.length = N → L.Nodup →
        (∀ a ∈ L, 1 ≤ a ∧ a < p) → (∀ a ∈ L, τ a ∈ L) → 4 ∣ N from
      fun L hlen hnd hbd hcl => hstrong N N (Nat.le_refl N) L hlen hnd hbd hcl
    intro M
    induction M with
    | zero =>
      intro N hN _ _ _ _ _
      have hN0 : N = 0 := by omega
      rw [hN0]; exact ⟨0, rfl⟩
    | succ M ih =>
      intro N hNM L hlen hnd hbd hcl
      cases L with
      | nil => simp at hlen; subst hlen; exact ⟨0, rfl⟩
      | cons a tl =>
        have ha_mem : a ∈ a :: tl := List.mem_cons_self ..
        have ⟨ha1, hap⟩ := hbd a ha_mem
        let a1 := τ a
        let a2 := τ a1
        let a3 := τ a2
        have ⟨ha1_1, ha1_p⟩ := hτ_nz a ha1 hap
        have ⟨ha2_1, ha2_p⟩ := hτ_nz a1 ha1_1 ha1_p
        have ⟨ha3_1, ha3_p⟩ := hτ_nz a2 ha2_1 ha2_p
        have hm1 : a1 ∈ a :: tl := hcl a ha_mem
        have hm2 : a2 ∈ a :: tl := hcl a1 hm1
        have hm3 : a3 ∈ a :: tl := hcl a2 hm2
        -- All 4 elements a, a1, a2, a3 are pairwise distinct!
        obtain ⟨hd01, hd02, hd03⟩ := hτ_ne a ha1 hap
        obtain ⟨hd12, hd13, _⟩ := hτ_ne a1 ha1_1 ha1_p
        obtain ⟨hd23, _, _⟩ := hτ_ne a2 ha2_1 ha2_p
        -- Filter out the 4-cycle {a, a1, a2, a3} to get L' of length N - 4!
        let L' := (a :: tl).filter (fun z => z != a && z != a1 && z != a2 && z != a3)
        have hL'_mem : ∀ z, z ∈ L' ↔ (z ∈ a :: tl ∧ z ≠ a ∧ z ≠ a1 ∧ z ≠ a2 ∧ z ≠ a3) := by
          intro z; simp only [L', List.mem_filter, Bool.and_eq_true, bne_iff_ne]
          constructor
          · intro ⟨hz, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩; exact ⟨hz, h1, h2, h3, h4⟩
          · intro ⟨hz, h1, h2, h3, h4⟩; exact ⟨hz, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
        have hL'_nd : L'.Nodup := hnd.filter _
        have hL'_bd : ∀ z ∈ L', 1 ≤ z ∧ z < p := fun z hz => hbd z ((hL'_mem z).mp hz).1
        have hL'_cl : ∀ z ∈ L', τ z ∈ L' := by
          intro z hz
          obtain ⟨hzL, hza, hza1, hza2, hza3⟩ := (hL'_mem z).mp hz
          have ⟨hz1, hzp⟩ := hbd z hzL
          refine (hL'_mem (τ z)).mpr ⟨hcl z hzL, ?_, ?_, ?_, ?_⟩
          · intro e; have := congrArg (fun u => τ (τ (τ u))) e
            rw [hτ4 z hz1 hzp] at this; exact hza3 this
          · intro e; have := congrArg (fun u => τ (τ (τ u))) e
            rw [hτ4 z hz1 hzp] at this; exact hza (this.trans (hτ4 a ha1 hap))
          · intro e; have := congrArg (fun u => τ (τ (τ u))) e
            rw [hτ4 z hz1 hzp] at this; exact hza1 (this.trans (hτ4 a1 ha1_1 ha1_p))
          · intro e; have := congrArg (fun u => τ (τ (τ u))) e
            rw [hτ4 z hz1 hzp] at this; exact hza2 (this.trans (hτ4 a2 ha2_1 ha2_p))
        -- Count removed elements: exactly 4 distinct elements {a, a1, a2, a3} lie in a :: tl!
        have hlen' : L'.length + 4 = N := by
          have hpart : ∀ (l : List Nat) (q : Nat → Bool),
              (l.filter q).length + (l.filter (fun z => !(q z))).length = l.length := by
            intro l q; induction l with
            | nil => rfl
            | cons x xs ihx => simp only [List.filter_cons]; cases q x <;> simp <;> omega
          have hcomp_len : ((a :: tl).filter (fun z => !(z != a && z != a1 && z != a2 && z != a3))).length = 4 := by
            let C := (a :: tl).filter (fun z => !(z != a && z != a1 && z != a2 && z != a3))
            have hC_nd : C.Nodup := hnd.filter _
            have hC_iff : ∀ z, z ∈ C ↔ z ∈ [a, a1, a2, a3] := by
              intro z; simp only [C, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · intro ⟨_, hq⟩
                by_cases h1 : z = a; · left; exact h1
                by_cases h2 : z = a1; · right; left; exact h2
                by_cases h3 : z = a2; · right; right; left; exact h3
                by_cases h4 : z = a3; · right; right; right; exact h4
                simp [h1, h2, h3, h4] at hq
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨List.mem_cons.mp ha_mem, by simp⟩
                · exact ⟨List.mem_cons.mp hm1, by simp⟩
                · exact ⟨List.mem_cons.mp hm2, by simp⟩
                · exact ⟨List.mem_cons.mp hm3, by simp⟩
            have h4_nd : ([a, a1, a2, a3] : List Nat).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
              exact ⟨⟨hd01.symm, hd02.symm, hd03.symm⟩, ⟨hd12.symm, hd13.symm⟩, hd23.symm⟩
            have hle1 : C.length ≤ 4 := hC_nd.length_le_of_subset (fun z hz => (hC_iff z).mp hz)
            have hle2 : 4 ≤ C.length := h4_nd.length_le_of_subset (fun z hz => (hC_iff z).mpr hz)
            exact Nat.le_antisymm hle1 hle2
          have hp0 := hpart (a :: tl) (fun z => z != a && z != a1 && z != a2 && z != a3)
          rw [hlen, hcomp_len] at hp0; exact hp0
        obtain ⟨k, hk⟩ := ih L'.length (by omega) L' rfl hL'_nd hL'_bd hL'_cl
        exact ⟨k + 1, by omega⟩
  -- Apply hdiv4 to L = (List.finRange (p - 1)).map (fun i => i.val + 1)!
  let L0 : List Nat := (List.finRange (p - 1)).map (fun i => i.val + 1)
  have hL0_len : L0.length = p - 1 := by simp [L0]
  have hL0_nd : L0.Nodup :=
    (List.nodup_finRange (p - 1)).map (fun i : Fin (p - 1) => i.val + 1)
      (fun u v hne heq => hne (Fin.ext (by omega)))
  have hL0_bd : ∀ a ∈ L0, 1 ≤ a ∧ a < p := by
    intro a ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; have := i.isLt; omega
  have hL0_cl : ∀ a ∈ L0, τ a ∈ L0 := by
    intro a ha
    have ⟨h1, h2⟩ := hL0_bd a ha
    have ⟨ht1, ht2⟩ := hτ_nz a h1 h2
    exact List.mem_map.mpr ⟨⟨τ a - 1, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
  obtain ⟨k, hk⟩ := hdiv4 (p - 1) L0 hL0_len hL0_nd hL0_bd hL0_cl
  omega

/-- Square-difference-free predicate on Z/pZ: no distinct x, y with (y - x) % p a nonzero square mod p. -/
def IsSqDiffFreeZMod (p : Nat) (A : Fin p → Bool) : Prop :=
  ∀ (x y s : Fin p), s.val ≠ 0 → A x = true → A y = true →
    (x.val + s.val * s.val) % p ≠ y.val

def cardFinBool (N : Nat) (A : Fin N → Bool) : Nat :=
  (List.finRange N).foldl (fun acc i => acc + if A i then 1 else 0) 0

/-- UNCONDITIONAL INFINITE PRIME THEOREM (S3 / OP-18):
    For EVERY prime p with p == 3 (mod 4), EVERY square-difference-free subset A of Z/pZ
    satisfies |A| <= 1 — and singleton {0} achieves |A| = 1, so r_sq(Z/pZ) = 1 identically
    for ALL primes p = 3, 7, 11, 19, 23, 31, 43, ...! -/
theorem s3_sarkozy_p_mod_3_eq_one (p : Nat) (hp : IsPrimeNat p) (hp3 : p % 4 = 3) :
    (∀ A : Fin p → Bool, IsSqDiffFreeZMod p A → cardFinBool p A ≤ 1) ∧
    (∃ A : Fin p → Bool, IsSqDiffFreeZMod p A ∧ cardFinBool p A = 1) := by
  have hp_ge3 : 3 ≤ p := by have := hp.1; omega
  -- Step 1: For EVERY d in {1, ..., p - 1}, EITHER d OR p - d is a nonzero square mod p!
  have hqr_dichotomy : ∀ d : Nat, 1 ≤ d → d < p →
      ∃ s : Fin p, s.val ≠ 0 ∧ ((s.val * s.val) % p = d ∨ (s.val * s.val) % p = p - d) := by
    let h := (p - 1) / 2
    have h2 : 2 * h = p - 1 := by omega
    let sq : Fin h → Nat := fun i => ((i.val + 1) * (i.val + 1)) % p
    let nsq : Fin h → Nat := fun i => p - sq i
    have hsq_bd : ∀ i : Fin h, 1 ≤ sq i ∧ sq i < p := by
      intro i
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_cases h0 : sq i = 0
      · exfalso; have hdiv : p ∣ (i.val + 1) * (i.val + 1) := Nat.dvd_of_mod_eq_zero h0
        rcases hp.2 (i.val + 1) (i.val + 1) hdiv with h' | h' <;>
        · obtain ⟨q, hq⟩ := h'; cases q with | zero => omega | succ q' =>
            have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
            have := i.isLt; omega
      · omega
    -- sq is injective on Fin h!
    have hsq_inj : ∀ i j : Fin h, sq i = sq j → i = j := by
      intro i j heq
      have hi := i.isLt; have hj := j.isLt
      let a := i.val + 1; let b := j.val + 1
      have hdiv : p ∣ (if a ≤ b then b - a else a - b) * (a + b) := by
        by_cases hle : a ≤ b
        · simp only [hle, ↓reduceIte]
          have hid : (b - a) * (a + b) + a * a = b * b := by
            have h1 : (b - a) * (a + b) = b * (a + b) - a * (a + b) := Nat.sub_mul b a (a + b)
            have h2 : a * (a + b) ≤ b * (a + b) := Nat.mul_le_mul_right _ hle
            have h3 : b * (a + b) = b * a + b * b := Nat.mul_add ..
            have h4 : a * (a + b) = a * a + a * b := Nat.mul_add ..
            have h5 : b * a = a * b := Nat.mul_comm b a
            omega
          have hmod : ((b - a) * (a + b)) % p = 0 :=
            mod_eq_zero_of_add_mod_eq (by rw [Nat.add_comm, hid]; exact heq.symm)
          exact Nat.dvd_of_mod_eq_zero hmod
        · simp only [hle, ↓reduceIte]
          have hid : (a - b) * (a + b) + b * b = a * a := by
            have h1 : (a - b) * (a + b) = a * (a + b) - b * (a + b) := Nat.sub_mul a b (a + b)
            have h2 : b * (a + b) ≤ a * (a + b) := Nat.mul_le_mul_right _ (by omega)
            have h3 : a * (a + b) = a * a + a * b := Nat.mul_add ..
            have h4 : b * (a + b) = b * a + b * b := Nat.mul_add ..
            have h5 : b * a = a * b := Nat.mul_comm b a
            omega
          have hmod : ((a - b) * (a + b)) % p = 0 :=
            mod_eq_zero_of_add_mod_eq (by rw [Nat.add_comm, hid]; exact heq)
          exact Nat.dvd_of_mod_eq_zero hmod
      have hndiv_sum : ¬ (p ∣ a + b) := by
        intro ⟨q, hq⟩; cases q with | zero => omega | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q'); omega
      rcases hp.2 _ (a + b) hdiv with h' | h'
      · obtain ⟨q, hq⟩ := h'
        cases q with
        | zero =>
          by_cases hle : a ≤ b
          · simp only [hle, ↓reduceIte, Nat.mul_zero] at hq; exact Fin.ext (by omega)
          · simp only [hle, ↓reduceIte, Nat.mul_zero] at hq; exact Fin.ext (by omega)
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          by_cases hle : a ≤ b
          · simp only [hle, ↓reduceIte] at hq; omega
          · simp only [hle, ↓reduceIte] at hq; omega
      · exact absurd h' hndiv_sum
    -- Q and -Q are DISJOINT because -1 is a QNR mod p!
    have hdisj : ∀ i j : Fin h, sq i ≠ nsq j := by
      intro i j heq
      have ⟨_, hjp⟩ := hsq_bd j
      have hsum : ((i.val + 1) * (i.val + 1) + (j.val + 1) * (j.val + 1)) % p = 0 := by
        have hp_eq : ((i.val + 1) * (i.val + 1)) % p + ((j.val + 1) * (j.val + 1)) % p = p := by
          dsimp [sq, nsq] at heq hjp; omega
        rw [Nat.add_mod, hp_eq, Nat.mod_self]
      obtain ⟨binv, _, _, hinv⟩ := prime_exists_mod_inv p (j.val + 1) hp (by omega) (by have := j.isLt; omega)
      let x := (i.val + 1) * binv
      have hx_sq : (x * x + 1) % p = 0 := by
        have h1 : (x * x + 1) % p =
            (((i.val + 1) * (i.val + 1) + (j.val + 1) * (j.val + 1)) * (binv * binv)) % p := by
          have hbb : (((j.val + 1) * (j.val + 1)) * (binv * binv)) % p = 1 % p := by
            have he : ((j.val + 1) * (j.val + 1)) * (binv * binv) = ((j.val + 1) * binv) * ((j.val + 1) * binv) := by ac_rfl
            rw [he, Nat.mul_mod, hinv, Nat.one_mul]
          have hxx : ((i.val + 1) * (i.val + 1)) * (binv * binv) = x * x := by dsimp [x]; ac_rfl
          calc (x * x + 1) % p
              = (x * x % p + 1 % p) % p := Nat.add_mod ..
            _ = (x * x % p + (((j.val + 1) * (j.val + 1)) * (binv * binv)) % p) % p := by rw [← hbb]
            _ = (x * x + ((j.val + 1) * (j.val + 1)) * (binv * binv)) % p := (Nat.add_mod ..).symm
            _ = (((i.val + 1) * (i.val + 1) + (j.val + 1) * (j.val + 1)) * (binv * binv)) % p := by
                  rw [Nat.add_mul ((i.val + 1) * (i.val + 1)), hxx]
        rw [h1, Nat.mul_mod, hsum, Nat.zero_mul, Nat.zero_mod]
      exact s3_neg_one_nonsquare_prime_mod_3 p hp hp3 x hx_sq
    -- Combined list Q ++ (-Q) is a Nodup list of length 2*h = p - 1 inside {1, ..., p - 1}, so hits EVERY d!
    let Q := (List.finRange h).map sq
    let NQ := (List.finRange h).map nsq
    have hQ_nd : Q.Nodup := (List.nodup_finRange h).map sq (fun i j hne heq => hne (hsq_inj i j heq))
    have hNQ_nd : NQ.Nodup := (List.nodup_finRange h).map nsq (fun i j hne heq => by
      apply hne; apply hsq_inj; dsimp [nsq] at heq
      have := (hsq_bd i).2; have := (hsq_bd j).2; omega)
    have hU_nd : (Q ++ NQ).Nodup := by
      rw [List.nodup_append]
      refine ⟨hQ_nd, hNQ_nd, fun u hu v hv heq => ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      exact hdisj i j heq
    have hU_len : (Q ++ NQ).length = p - 1 := by simp [Q, NQ]; omega
    intro d hd1 hdp
    let full := (List.finRange (p - 1)).map (fun i => i.val + 1)
    have hd_full : d ∈ full := List.mem_map.mpr ⟨⟨d - 1, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
    have hd_mem : d ∈ Q ++ NQ := by
      apply Classical.byContradiction; intro hnot
      have hsub : ∀ z ∈ Q ++ NQ, z ∈ full.erase d := by
        intro z hz
        have hzne : z ≠ d := fun e => hnot (e ▸ hz)
        refine (List.mem_erase_of_ne hzne).mpr ?_
        rcases List.mem_append.mp hz with hq | hnq
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
          have ⟨h1, h2⟩ := hsq_bd i
          exact List.mem_map.mpr ⟨⟨sq i - 1, by omega⟩, List.mem_finRange _, by dsimp; omega⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnq
          have ⟨h1, h2⟩ := hsq_bd i
          exact List.mem_map.mpr ⟨⟨nsq i - 1, by dsimp [nsq]; omega⟩, List.mem_finRange _, by dsimp [nsq]; omega⟩
      have hle := hU_nd.length_le_of_subset hsub
      have her : (full.erase d).length = p - 2 := by
        rw [List.length_erase_of_mem hd_full]; simp [full]; omega
      omega
    rcases List.mem_append.mp hd_mem with hq | hnq
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hq
      exact ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by simp, Or.inl hi⟩
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp hnq
      have ⟨h1, h2⟩ := hsq_bd i
      exact ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by simp, Or.inr (by dsimp [nsq, sq] at hi h2 ⊢; omega)⟩
  -- Step 2: Any two distinct elements x, y in A yield a forbidden square difference!
  constructor
  · intro A hFree
    have hatmost1 : ∀ x y : Fin p, A x = true → A y = true → x = y := by
      intro x y hx hy
      apply Classical.byContradiction; intro hne
      let d := (y.val + p - x.val) % p
      have hd_bd : 1 ≤ d ∧ d < p := by
        have hxlt := x.isLt; have hylt := y.isLt
        have hvne : x.val ≠ y.val := fun e => hne (Fin.ext e)
        dsimp [d]
        refine ⟨?_, Nat.mod_lt _ (by omega)⟩
        by_cases hle : x.val ≤ y.val
        · have : y.val + p - x.val = (y.val - x.val) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨s, hs, hsq⟩ := hqr_dichotomy d hd_bd.1 hd_bd.2
      rcases hsq with h1 | h2
      · apply hFree x y s hs hx hy
        have hxlt := x.isLt; have hylt := y.isLt
        rw [← add_mod_right, h1, add_mod_right]
        have : x.val + (y.val + p - x.val) = y.val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
      · apply hFree y x s hs hy hx
        have hxlt := x.isLt; have hylt := y.isLt
        rw [← add_mod_right, h2]
        by_cases hle : x.val ≤ y.val
        · have hre : d = y.val - x.val := by
            dsimp [d]; have : y.val + p - x.val = (y.val - x.val) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hre]; have : y.val + (p - (y.val - x.val)) = x.val + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
        · have hre : d = y.val + p - x.val := by dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hre]; have : y.val + (p - (y.val + p - x.val)) = x.val := by omega
          rw [this, Nat.mod_eq_of_lt hxlt]
    -- A boolean predicate on Fin p true at <= 1 point has cardFinBool <= 1!
    unfold cardFinBool
    have haux : ∀ (l : List (Fin p)), l.Nodup →
        (∀ x ∈ l, ∀ y ∈ l, A x = true → A y = true → x = y) →
        l.foldl (fun acc i => acc + if A i then 1 else 0) 0 ≤ 1 := by
      intro l
      have hsh : ∀ (l' : List (Fin p)) (a : Nat),
          l'.foldl (fun acc i => acc + if A i then 1 else 0) a =
          a + l'.foldl (fun acc i => acc + if A i then 1 else 0) 0 := by
        intro l'; induction l' with
        | nil => intro a; simp
        | cons hd tl ih =>
          intro a; simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (a + _), ih (if A hd then 1 else 0)]; omega
      induction l with
      | nil => intro _ _; exact Nat.zero_le 1
      | cons hd tl ih =>
        intro hnd huniq
        obtain ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hsh tl _]
        cases hA : A hd
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih hnd_tl (fun x hx y hy => huniq x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        · simp only [↓reduceIte]
          have htl0 : ∀ x ∈ tl, A x = false := by
            intro x hx
            cases hAx : A x
            · rfl
            · exfalso
              have heq := huniq hd (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) hA hAx
              exact hnotmem (heq ▸ hx)
          have hfold0 : ∀ (l' : List (Fin p)), (∀ x ∈ l', A x = false) →
              l'.foldl (fun acc i => acc + if A i then 1 else 0) 0 = 0 := by
            intro l'; induction l' with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro h0; simp only [List.foldl_cons, h0 x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ihx (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
          rw [hfold0 tl htl0]; omega
    exact haux (List.finRange p) (List.nodup_finRange p) (fun x _ y _ => hatmost1 x y)
  · -- Singleton {0} achieves cardinality 1 and is trivially square-difference-free!
    let S0 : Fin p → Bool := fun x => x.val == 0
    refine ⟨S0, ?_, ?_⟩
    · intro x y s hs hx hy
      simp only [S0, beq_iff_eq] at hx hy
      rw [hx, hy, Nat.zero_add]
      intro hdiv0
      have hdiv : p ∣ s.val * s.val := Nat.dvd_of_mod_eq_zero hdiv0
      rcases hp.2 s.val s.val hdiv with h | h <;>
      · obtain ⟨q, hq⟩ := h; cases q with | zero => omega | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          have := s.isLt; omega
    · unfold cardFinBool
      have hcast : (((List.finRange p).foldl (fun acc i => acc + if S0 i then 1 else 0) 0 : Nat) : Int) =
          sumFin p (fun i => if S0 i then 1 else 0) := by
        unfold sumFin
        have haux : ∀ (l : List (Fin p)) (a : Nat),
            ((l.foldl (fun acc i => acc + if S0 i then 1 else 0) a : Nat) : Int) =
            (a : Int) + (l.map (fun i => if S0 i then (1 : Int) else 0)).sum := by
          intro l; induction l with
          | nil => intro a; simp
          | cons hd tl ih =>
            intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih]; cases S0 hd <;> simp <;> omega
        have h0 := haux (List.finRange p) 0; simp only [Int.natCast_zero, Int.zero_add] at h0; exact h0
      let z0 : Fin p := ⟨0, by omega⟩
      have hrew : ∀ i : Fin p, (if S0 i then (1 : Int) else 0) = if i = z0 then 1 else 0 := by
        intro i; by_cases hi : i = z0
        · subst hi; simp [S0, z0]
        · have hne : i.val ≠ 0 := fun e => hi (Fin.ext e)
          simp [S0, hi, hne]
      rw [sumFin_congr hrew, sumFin_kronecker] at hcast
      omega

private theorem isPrimeNat_7 : IsPrimeNat 7 := by
  refine ⟨by omega, fun a b h => ?_⟩
  have hmod : ((a % 7) * (b % 7)) % 7 = 0 := by
    rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hfin : ∀ u v : Fin 7, (u.val * v.val) % 7 = 0 → u.val = 0 ∨ v.val = 0 := by decide
  rcases hfin ⟨a % 7, Nat.mod_lt _ (by omega)⟩ ⟨b % 7, Nat.mod_lt _ (by omega)⟩ hmod with ha | hb
  · left; exact Nat.dvd_of_mod_eq_zero ha
  · right; exact Nat.dvd_of_mod_eq_zero hb

private theorem isPrimeNat_11 : IsPrimeNat 11 := by
  refine ⟨by omega, fun a b h => ?_⟩
  have hmod : ((a % 11) * (b % 11)) % 11 = 0 := by
    rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hfin : ∀ u v : Fin 11, (u.val * v.val) % 11 = 0 → u.val = 0 ∨ v.val = 0 := by decide
  rcases hfin ⟨a % 11, Nat.mod_lt _ (by omega)⟩ ⟨b % 11, Nat.mod_lt _ (by omega)⟩ hmod with ha | hb
  · left; exact Nat.dvd_of_mod_eq_zero ha
  · right; exact Nat.dvd_of_mod_eq_zero hb

/-- Exact square-difference-free numbers r_sq(Z/7Z) = 1 and r_sq(Z/11Z) = 1
    (direct corollaries of the infinite prime theorem s3_sarkozy_p_mod_3_eq_one!). -/
theorem s3_rsq_z7_exact :
    (∀ A : Fin 7 → Bool, IsSqDiffFreeZMod 7 A → cardFinBool 7 A ≤ 1) ∧
    (∃ A : Fin 7 → Bool, IsSqDiffFreeZMod 7 A ∧ cardFinBool 7 A = 1) :=
  s3_sarkozy_p_mod_3_eq_one 7 isPrimeNat_7 rfl

theorem s3_rsq_z11_exact :
    (∀ A : Fin 11 → Bool, IsSqDiffFreeZMod 11 A → cardFinBool 11 A ≤ 1) ∧
    (∃ A : Fin 11 → Bool, IsSqDiffFreeZMod 11 A ∧ cardFinBool 11 A = 1) :=
  s3_sarkozy_p_mod_3_eq_one 11 isPrimeNat_11 rfl

/-- Exact r_sq(Z/5Z) = 2 (pure kernel, zero native_decide). -/
def checkRsqZ5 : Bool :=
  (List.finRange 32).all fun m =>
    let ok := (List.finRange 5).all fun x =>
      if !m.val.testBit x.val then true
      else !(m.val.testBit ((x.val + 1) % 5)) && !(m.val.testBit ((x.val + 4) % 5))
    if ok then popN 5 m.val ≤ 2 else true

theorem checkRsqZ5_valid : checkRsqZ5 = true := by decide +kernel

private def maskOfBool (N : Nat) (A : Fin N → Bool) : Nat :=
  (List.finRange N).foldl (fun acc i => if A i then acc ||| (1 <<< i.val) else acc) 0

private theorem testBit_maskOfBool (N : Nat) (A : Fin N → Bool) (x : Fin N) :
    (maskOfBool N A).testBit x.val = A x := by
  unfold maskOfBool
  have haux : ∀ (l : List (Fin N)) (acc : Nat),
      (l.foldl (fun a i => if A i then a ||| (1 <<< i.val) else a) acc).testBit x.val =
      (acc.testBit x.val || (x ∈ l && A x)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons, List.mem_cons]; rw [ih]
      have hstep : (if A hd then acc ||| (1 <<< hd.val) else acc).testBit x.val =
          (acc.testBit x.val || (hd == x && A x)) := by
        by_cases hhx : hd = x
        · subst hhx; cases hA : A hd
          · simp
          · simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
            rw [testBit_or_shift_s1]; simp
        · have hne : hd.val ≠ x.val := fun e => hhx (Fin.ext e)
          have hbeq : (hd == x) = false := by simp [hhx]
          have hbeq2 : (hd.val == x.val) = false := by simp [hne]
          simp only [hbeq, Bool.false_and, Bool.or_false]
          cases A hd
          · rfl
          · simp only [↓reduceIte]; rw [testBit_or_shift_s1, hbeq2, Bool.or_false]
      rw [hstep]
      by_cases hhx : hd = x
      · subst hhx; simp only [beq_self_eq_true, true_or, decide_true, Bool.true_and]
        cases acc.testBit hd.val <;> cases A hd <;> cases decide (hd ∈ tl) <;> rfl
      · have hbeq : (hd == x) = false := by simp [hhx]
        have hmem : (x = hd ∨ x ∈ tl) ↔ x ∈ tl := by
          constructor
          · rintro (rfl | h); exact absurd rfl hhx; exact h
          · exact Or.inr
        simp [hbeq, hmem]
  rw [haux (List.finRange N) 0]; simp [List.mem_finRange]

private theorem maskOfBool_lt (N : Nat) (A : Fin N → Bool) : maskOfBool N A < 2 ^ N := by
  unfold maskOfBool
  have haux : ∀ (l : List (Fin N)) (acc : Nat), acc < 2 ^ N →
      l.foldl (fun a i => if A i then a ||| (1 <<< i.val) else a) acc < 2 ^ N := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons hd tl ih =>
      intro acc ha; simp only [List.foldl_cons]; apply ih
      cases A hd
      · exact ha
      · have hpow : 1 <<< hd.val < 2 ^ N := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hd.isLt
        exact Nat.or_lt_two_pow (n := N) ha hpow
  exact haux (List.finRange N) 0 (Nat.pow_pos (by omega))

private theorem cardFinBool_eq_popN (N : Nat) (A : Fin N → Bool) :
    cardFinBool N A = popN N (maskOfBool N A) := by
  unfold cardFinBool popN
  simp only [testBit_maskOfBool]

theorem s3_rsq_z5_exact :
    (∀ A : Fin 5 → Bool, IsSqDiffFreeZMod 5 A → cardFinBool 5 A ≤ 2) ∧
    (∃ A : Fin 5 → Bool, IsSqDiffFreeZMod 5 A ∧ cardFinBool 5 A = 2) := by
  constructor
  · intro A hFree
    rw [cardFinBool_eq_popN]
    let m : Fin 32 := ⟨maskOfBool 5 A, maskOfBool_lt 5 A⟩
    have hchk := checkRsqZ5_valid
    unfold checkRsqZ5 at hchk
    have hm := (List.all_eq_true.mp hchk) m (List.mem_finRange m)
    have hok : ∀ x : Fin 5, x ∈ List.finRange 5 →
        (if !m.val.testBit x.val then true
         else !(m.val.testBit ((x.val + 1) % 5)) && !(m.val.testBit ((x.val + 4) % 5))) = true := by
      intro x _
      dsimp [m]; rw [testBit_maskOfBool]
      cases hAx : A x
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · have h1 := testBit_maskOfBool 5 A ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
          rw [h1]; cases hy : A ⟨(x.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
          · rfl
          · exfalso; exact hFree x _ ⟨1, by omega⟩ (by simp) hAx hy rfl
        · have h4 := testBit_maskOfBool 5 A ⟨(x.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
          rw [h4]; cases hy : A ⟨(x.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
          · rfl
          · exfalso; exact hFree x _ ⟨2, by omega⟩ (by simp) hAx hy rfl
    have hok_bool : ((List.finRange 5).all fun x =>
        if !m.val.testBit x.val then true
        else !(m.val.testBit ((x.val + 1) % 5)) && !(m.val.testBit ((x.val + 4) % 5))) = true :=
      List.all_eq_true.mpr hok
    dsimp only at hm
    rw [hok_bool] at hm
    simpa using hm
  · let W : Fin 5 → Bool := fun x => x.val == 0 || x.val == 2
    refine ⟨W, ?_, by decide⟩
    intro x y s hs hx hy
    have hfin : ∀ x y s : Fin 5, s.val ≠ 0 → W x = true → W y = true → (x.val + s.val * s.val) % 5 ≠ y.val := by decide
    exact hfin x y s hs hx hy

/-- Exact r_sq(Z/13Z) = 3 (pure kernel, 64 subsets after translating 0 in A, zero native_decide!). -/
def nqr13 : List Nat := [2, 5, 6, 7, 8, 11]

def checkRsqZ13 : Bool :=
  (List.finRange 64).all fun mask =>
    let elems := (List.finRange 6).filterMap fun i =>
      if mask.val.testBit i.val then some (nqr13.getD i.val 0) else none
    let ok := elems.all fun a =>
      elems.all fun b =>
        let d := (b + 13 - a) % 13
        !(d == 1 || d == 3 || d == 4 || d == 9 || d == 10 || d == 12)
    if ok then 1 + elems.length ≤ 3 else true

theorem checkRsqZ13_valid : checkRsqZ13 = true := by decide +kernel

theorem s3_rsq_z13_exact :
    (∀ A : Fin 13 → Bool, IsSqDiffFreeZMod 13 A → cardFinBool 13 A ≤ 3) ∧
    (∃ A : Fin 13 → Bool, IsSqDiffFreeZMod 13 A ∧ cardFinBool 13 A = 3) := by
  constructor
  · intro A hFree
    by_cases hex : ∃ x0 : Fin 13, A x0 = true
    · obtain ⟨x0, hx0⟩ := hex
      -- Translate A by -x0 so B(0) = true, preserving IsSqDiffFreeZMod and cardFinBool!
      let B : Fin 13 → Bool := fun u => A ⟨(x0.val + u.val) % 13, Nat.mod_lt _ (by omega)⟩
      have hB0 : B ⟨0, by omega⟩ = true := by
        dsimp [B]
        have : (⟨x0.val % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = x0 :=
          Fin.ext (Nat.mod_eq_of_lt x0.isLt)
        rw [this]; exact hx0
      have hBFree : IsSqDiffFreeZMod 13 B := by
        intro u v s hs hu hv heq
        apply hFree ⟨(x0.val + u.val) % 13, Nat.mod_lt _ (by omega)⟩
                    ⟨(x0.val + v.val) % 13, Nat.mod_lt _ (by omega)⟩ s hs hu hv
        have h1 : (((x0.val + u.val) % 13) + s.val * s.val) % 13 =
            (x0.val + ((u.val + s.val * s.val) % 13)) % 13 := by
          rw [add_mod_left, add_mod_right, Nat.add_assoc]
        rw [h1, heq]
      -- B vanishes on all 6 nonzero squares mod 13: {1, 3, 4, 9, 10, 12}!
      have hB_sq0 : ∀ u : Fin 13, u.val ∈ [1, 3, 4, 9, 10, 12] → B u = false := by
        intro u hu
        cases hBu : B u
        · rfl
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with h | h | h | h | h | h
          · exact hBFree ⟨0, by omega⟩ u ⟨1, by omega⟩ (by simp) hB0 hBu (by simp [h])
          · exact hBFree ⟨0, by omega⟩ u ⟨4, by omega⟩ (by simp) hB0 hBu (by simp [h])
          · exact hBFree ⟨0, by omega⟩ u ⟨2, by omega⟩ (by simp) hB0 hBu (by simp [h])
          · exact hBFree ⟨0, by omega⟩ u ⟨3, by omega⟩ (by simp) hB0 hBu (by simp [h])
          · exact hBFree ⟨0, by omega⟩ u ⟨6, by omega⟩ (by simp) hB0 hBu (by simp [h])
          · exact hBFree ⟨0, by omega⟩ u ⟨5, by omega⟩ (by simp) hB0 hBu (by simp [h])
      -- Extract B on the 6 non-square positions [2, 5, 6, 7, 8, 11]!
      let b0 := B ⟨2, by omega⟩; let b1 := B ⟨5, by omega⟩; let b2 := B ⟨6, by omega⟩
      let b3 := B ⟨7, by omega⟩; let b4 := B ⟨8, by omega⟩; let b5 := B ⟨11, by omega⟩
      -- B's card = 1 + (b0 + b1 + b2 + b3 + b4 + b5) <= 3 via 64-case kernel decide!
      have hcard_eq : cardFinBool 13 A = cardFinBool 13 B := by
        let φ : Fin 13 → Fin 13 := fun u => ⟨(x0.val + u.val) % 13, Nat.mod_lt _ (by omega)⟩
        let ψ : Fin 13 → Fin 13 := fun y => ⟨(y.val + (13 - x0.val)) % 13, Nat.mod_lt _ (by omega)⟩
        have hleft : ∀ u, ψ (φ u) = u := by
          intro u; apply Fin.ext; dsimp [φ, ψ]; have := x0.isLt; have := u.isLt; omega
        have hright : ∀ y, φ (ψ y) = y := by
          intro y; apply Fin.ext; dsimp [φ, ψ]; have := x0.isLt; have := y.isLt; omega
        have hcast : ∀ f : Fin 13 → Bool,
            (((List.finRange 13).foldl (fun acc i => acc + if f i then 1 else 0) 0 : Nat) : Int) =
            sumFin 13 (fun i => if f i then 1 else 0) := by
          intro f; unfold sumFin
          have haux : ∀ (l : List (Fin 13)) (a : Nat),
              ((l.foldl (fun acc i => acc + if f i then 1 else 0) a : Nat) : Int) =
              (a : Int) + (l.map (fun i => if f i then (1 : Int) else 0)).sum := by
            intro l; induction l with
            | nil => intro a; simp
            | cons hd tl ih =>
              intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
              rw [ih]; cases f hd <;> simp <;> omega
          have h0 := haux (List.finRange 13) 0; simp only [Int.natCast_zero, Int.zero_add] at h0; exact h0
        have hsum : sumFin 13 (fun u => if B u then 1 else 0) = sumFin 13 (fun y => if A y then 1 else 0) :=
          (sumFin_bij φ ψ hleft hright (f := fun y => if A y then 1 else 0))
        unfold cardFinBool; have h1 := hcast A; have h2 := hcast B; omega
      have hB_card : cardFinBool 13 B =
          1 + (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
              (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) := by
        unfold cardFinBool
        have hfr13 : List.finRange 13 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
            ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩,
            ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩] := rfl
        rw [hfr13]; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
        have s1 := hB_sq0 ⟨1, by omega⟩ (by simp)
        have s3 := hB_sq0 ⟨3, by omega⟩ (by simp)
        have s4 := hB_sq0 ⟨4, by omega⟩ (by simp)
        have s9 := hB_sq0 ⟨9, by omega⟩ (by simp)
        have s10 := hB_sq0 ⟨10, by omega⟩ (by simp)
        have s12 := hB_sq0 ⟨12, by omega⟩ (by simp)
        rw [hB0, s1, s3, s4, s9, s10, s12]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rfl
      -- Now verify the 6 booleans (b0..b5) satisfy the pairwise non-square constraints => sum <= 2!
      have hpair : ∀ (u v : Fin 13), B u = true → B v = true →
          let d := (v.val + 13 - u.val) % 13
          !(d == 1 || d == 3 || d == 4 || d == 9 || d == 10 || d == 12) = true := by
        intro u v hu hv
        have hnd : ∀ s : Fin 13, s.val ≠ 0 → (v.val + 13 - u.val) % 13 ≠ (s.val * s.val) % 13 := by
          intro s hs heq
          apply hBFree u v s hs hu hv
          have := u.isLt; have := v.isLt
          rw [← add_mod_right, ← heq, add_mod_right]
          by_cases hle : u.val ≤ v.val
          · have hre : (v.val + 13 - u.val) % 13 = v.val - u.val := by
              calc (v.val + 13 - u.val) % 13 = ((v.val - u.val) + 13) % 13 := congrArg (· % 13) (by omega)
                _ = (v.val - u.val) % 13 := Nat.add_mod_right ..
                _ = v.val - u.val := Nat.mod_eq_of_lt (by omega)
            rw [← add_mod_right, hre]
            calc (u.val + (v.val - u.val)) % 13 = v.val % 13 := congrArg (· % 13) (by omega)
              _ = v.val := Nat.mod_eq_of_lt (by omega)
          · calc (u.val + (v.val + 13 - u.val)) % 13 = (v.val + 13) % 13 := congrArg (· % 13) (by omega)
              _ = v.val % 13 := Nat.add_mod_right ..
              _ = v.val := Nat.mod_eq_of_lt (by omega)
        have n1 : (v.val + 13 - u.val) % 13 ≠ 1 := by simpa using hnd ⟨1, by omega⟩ (by simp)
        have n3 : (v.val + 13 - u.val) % 13 ≠ 3 := by simpa using hnd ⟨4, by omega⟩ (by simp)
        have n4 : (v.val + 13 - u.val) % 13 ≠ 4 := by simpa using hnd ⟨2, by omega⟩ (by simp)
        have n9 : (v.val + 13 - u.val) % 13 ≠ 9 := by simpa using hnd ⟨3, by omega⟩ (by simp)
        have n10 : (v.val + 13 - u.val) % 13 ≠ 10 := by simpa using hnd ⟨6, by omega⟩ (by simp)
        have n12 : (v.val + 13 - u.val) % 13 ≠ 12 := by simpa using hnd ⟨5, by omega⟩ (by simp)
        dsimp only
        simp [n1, n3, n4, n9, n10, n12]
      -- Pure 64-case boolean lemma checked by kernel decide!
      have h64 : ∀ (c0 c1 c2 c3 c4 c5 : Bool),
          let val : Fin 6 → Nat := fun i => match i.val with | 0 => 2 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 8 | _ => 11
          let on : Fin 6 → Bool := fun i => match i.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5
          (∀ i j : Fin 6, on i = true → on j = true →
            let d := (val j + 13 - val i) % 13
            !(d == 1 || d == 3 || d == 4 || d == 9 || d == 10 || d == 12) = true) →
          (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) +
          (if c3 then 1 else 0) + (if c4 then 1 else 0) + (if c5 then 1 else 0) ≤ 2 := by
        decide +kernel
      let idx : Fin 6 → Fin 13 := fun i =>
        match i.val with
        | 0 => ⟨2, by omega⟩ | 1 => ⟨5, by omega⟩ | 2 => ⟨6, by omega⟩
        | 3 => ⟨7, by omega⟩ | 4 => ⟨8, by omega⟩ | _ => ⟨11, by omega⟩
      have hval : ∀ k : Fin 6,
          (match k.val with | 0 => 2 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 8 | _ => 11) = (idx k).val := by
        intro ⟨kv, hkv⟩
        match kv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
      have hon : ∀ k : Fin 6,
          (match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5) = B (idx k) := by
        intro ⟨kv, hkv⟩
        match kv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
      have h6 := h64 b0 b1 b2 b3 b4 b5 (by
        intro i j hi hj
        dsimp only at hi hj ⊢
        rw [hval i, hval j]
        rw [hon i] at hi
        rw [hon j] at hj
        exact hpair (idx i) (idx j) hi hj)
      omega
    · -- A is empty -> cardFinBool 13 A = 0 <= 3!
      have h0 : ∀ x : Fin 13, A x = false := by
        intro x
        cases h : A x
        · rfl
        · exfalso; exact hex ⟨x, h⟩
      unfold cardFinBool
      have hfold0 : ∀ (l : List (Fin 13)), l.foldl (fun acc i => acc + if A i then 1 else 0) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons hd tl ih => simp only [List.foldl_cons, h0 hd, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
      rw [hfold0]; omega
  · -- Witness [0, 2, 7] mod 13 (differences 2, 5, 6, 7, 8, 11 — ALL non-squares!)
    let W : Fin 13 → Bool := fun x => x.val == 0 || x.val == 2 || x.val == 7
    refine ⟨W, ?_, by decide⟩
    intro x y s hs hx hy
    have hfin : ∀ x y s : Fin 13, s.val ≠ 0 → W x = true → W y = true → (x.val + s.val * s.val) % 13 ≠ y.val := by decide
    exact hfin x y s hs hx hy

/-! ## Part 4: Singularity S4 (OP-19) — Higher-Order U^s Inverse & Quadratic-Phase Obstruction -/

/-- Exact 3rd-order discrete derivative vanishing of symmetric quadratic forms over F_3^n:
    for EVERY n, symmetric M, and x, h1, h2, h3 in F_3^n, the alternating 8-corner sum
    of q(x) = x^T M x over the 3-cube {x + e1*h1 + e2*h2 + e3*h3} is 0 (mod 3)!
    Combined with m03_quadratic_gauss_sum_full_rank (|S(M)|^2 = 3^n), this exhibits an exact
    U^2 vs U^3 separation: exponentially small linear Fourier bias (3^(-n/2)) yet maximal U^3 phase! -/
theorem s4_u2_vs_u3_quadratic_phase_separation (n : Nat) (M : Fin n → Fin n → Nat)
    (hSym : ∀ i j, M i j = M j i)
    (hFull : ∀ h : Fin (3 ^ n), inKerF3 n M h = true → h.val = 0) :
    -- (1) Full-rank quadratic phase has exponentially small linear Fourier bias |S(M)|^2 = 3^n:
    Eisenstein.normSq (quadGaussSumF3 n M) = (3 ^ n : Int) ∧
    -- (2) Its 3rd discrete derivative vanishes identically mod 3 on EVERY 3-cube (x, h1, h2, h3):
    (∀ x h1 h2 h3 : Nat,
      let q := fun u => quadBilinF3 n M u u
      let x1 := addF3 n x h1
      let x2 := addF3 n x h2
      let x3 := addF3 n x h3
      let x12 := addF3 n x1 h2
      let x13 := addF3 n x1 h3
      let x23 := addF3 n x2 h3
      let x123 := addF3 n x12 h3
      (q x123 + q x1 + q x2 + q x3) % 3 = (q x12 + q x13 + q x23 + q x) % 3) := by
  refine ⟨m03_quadratic_gauss_sum_full_rank n M hSym hFull, ?_⟩
  intro x h1 h2 h3
  -- Helper: q(a + b) == q(a) + 2*B(a, b) + q(b) (mod 3) AND B(a + b, c) == B(a, c) + B(b, c) (mod 3)!
  -- Direct coordinate-level proof: unfold quadBilinF3 and expand each (i, j) term mod 3!
  have htr : ∀ a b i, i < n → trit (addF3 n a b) i = (trit a i + trit b i) % 3 :=
    fun a b i hi => trit_addF3 n a b i hi
  -- Prove termwise for every pair (i, j) in Fin n x Fin n, then lift across the double foldl!
  have hterm : ∀ (a b c d a' b' c' d' : Nat),
      let t123 := (a + b + c + d) % 3
      let t12 := (a + b + c) % 3
      let t13 := (a + b + d) % 3
      let t23 := (a + c + d) % 3
      let t1 := (a + b) % 3
      let t2 := (a + c) % 3
      let t3 := (a + d) % 3
      let t0 := a % 3
      let u123 := (a' + b' + c' + d') % 3
      let u12 := (a' + b' + c') % 3
      let u13 := (a' + b' + d') % 3
      let u23 := (a' + c' + d') % 3
      let u1 := (a' + b') % 3
      let u2 := (a' + c') % 3
      let u3 := (a' + d') % 3
      let u0 := a' % 3
      (t123 * u123 + t1 * u1 + t2 * u2 + t3 * u3) % 3 =
      (t12 * u12 + t13 * u13 + t23 * u23 + t0 * u0) % 3 := by
    intro a b c d a' b' c' d'
    -- Pure algebraic identity in Z/3Z:
    -- (a+b+c+d)(a'+b'+c'+d') + (a+b)(a'+b') + (a+c)(a'+c') + (a+d)(a'+d')
    --   = (a+b+c)(a'+b'+c') + (a+b+d)(a'+b'+d') + (a+c+d)(a'+c'+d') + a*a' (EXACTLY OVER NAT!!)!
    have hid : ∀ A B C D A' B' C' D' : Nat,
        (A + B + C + D) * (A' + B' + C' + D') + (A + B) * (A' + B') + (A + C) * (A' + C') + (A + D) * (A' + D') =
        (A + B + C) * (A' + B' + C') + (A + B + D) * (A' + B' + D') + (A + C + D) * (A' + C' + D') + A * A' := by
      intro A B C D A' B' C' D'
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hsum4 : ∀ u1 v1 u2 v2 u3 v3 u4 v4 : Nat,
        ((u1 % 3) * (v1 % 3) + (u2 % 3) * (v2 % 3) + (u3 % 3) * (v3 % 3) + (u4 % 3) * (v4 % 3)) % 3 =
        (u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) % 3 := by
      intro u1 v1 u2 v2 u3 v3 u4 v4
      have m1 : ((u1 % 3) * (v1 % 3)) % 3 = (u1 * v1) % 3 := (Nat.mul_mod u1 v1 3).symm
      have m2 : ((u2 % 3) * (v2 % 3)) % 3 = (u2 * v2) % 3 := (Nat.mul_mod u2 v2 3).symm
      have m3 : ((u3 % 3) * (v3 % 3)) % 3 = (u3 * v3) % 3 := (Nat.mul_mod u3 v3 3).symm
      have m4 : ((u4 % 3) * (v4 % 3)) % 3 = (u4 * v4) % 3 := (Nat.mul_mod u4 v4 3).symm
      omega
    have hL := hsum4 (a + b + c + d) (a' + b' + c' + d') (a + b) (a' + b') (a + c) (a' + c') (a + d) (a' + d')
    have hR := hsum4 (a + b + c) (a' + b' + c') (a + b + d) (a' + b' + d') (a + c + d) (a' + c' + d') a a'
    dsimp only
    rw [hL, hR, hid]
  -- Lift across foldl!
  have hfold_congr : ∀ {α : Type} (l : List α) (f1 f2 f3 f4 g1 g2 g3 g4 : α → Nat),
      (∀ z ∈ l, (f1 z + f2 z + f3 z + f4 z) % 3 = (g1 z + g2 z + g3 z + g4 z) % 3) →
      (l.foldl (fun acc z => acc + f1 z) 0 + l.foldl (fun acc z => acc + f2 z) 0 +
       l.foldl (fun acc z => acc + f3 z) 0 + l.foldl (fun acc z => acc + f4 z) 0) % 3 =
      (l.foldl (fun acc z => acc + g1 z) 0 + l.foldl (fun acc z => acc + g2 z) 0 +
       l.foldl (fun acc z => acc + g3 z) 0 + l.foldl (fun acc z => acc + g4 z) 0) % 3 := by
    intro α l f1 f2 f3 f4 g1 g2 g3 g4 hpt
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift tl f1 (f1 hd), foldl_add_shift tl f2 (f2 hd),
          foldl_add_shift tl f3 (f3 hd), foldl_add_shift tl f4 (f4 hd),
          foldl_add_shift tl g1 (g1 hd), foldl_add_shift tl g2 (g2 hd),
          foldl_add_shift tl g3 (g3 hd), foldl_add_shift tl g4 (g4 hd)]
      have hhd := hpt hd (List.mem_cons_self ..)
      have htl := ih (fun z hz => hpt z (List.mem_cons_of_mem _ hz))
      omega
  dsimp only [quadBilinF3]
  apply hfold_congr (List.finRange n)
  intro i _
  apply hfold_congr (List.finRange n)
  intro j _
  have hi := i.isLt; have hj := j.isLt
  have htr_eq : ∀ (u : Nat), u < n →
      trit (addF3 n (addF3 n (addF3 n x h1) h2) h3) u = (trit x u + trit h1 u + trit h2 u + trit h3 u) % 3 ∧
      trit (addF3 n (addF3 n x h1) h2) u = (trit x u + trit h1 u + trit h2 u) % 3 ∧
      trit (addF3 n (addF3 n x h1) h3) u = (trit x u + trit h1 u + trit h3 u) % 3 ∧
      trit (addF3 n (addF3 n x h2) h3) u = (trit x u + trit h2 u + trit h3 u) % 3 ∧
      trit (addF3 n x h1) u = (trit x u + trit h1 u) % 3 ∧
      trit (addF3 n x h2) u = (trit x u + trit h2 u) % 3 ∧
      trit (addF3 n x h3) u = (trit x u + trit h3 u) % 3 ∧
      trit x u = trit x u % 3 := by
    intro u hu
    have h1' := htr x h1 u hu
    have h2' := htr x h2 u hu
    have h3' := htr x h3 u hu
    have h12' := htr (addF3 n x h1) h2 u hu
    have h13' := htr (addF3 n x h1) h3 u hu
    have h23' := htr (addF3 n x h2) h3 u hu
    have h123' := htr (addF3 n (addF3 n x h1) h2) h3 u hu
    have htr_lt : trit x u < 3 := by unfold trit; exact Nat.mod_lt _ (by omega)
    refine ⟨?_, ?_, ?_, ?_, h1', h2', h3', (Nat.mod_eq_of_lt htr_lt).symm⟩
    · rw [h123', h12', h1']; omega
    · rw [h12', h1']; omega
    · rw [h13', h1']; omega
    · rw [h23', h2']; omega
  obtain ⟨hi123, hi12, hi13, hi23, hi1, hi2, hi3, hi0⟩ := htr_eq i.val hi
  obtain ⟨hj123, hj12, hj13, hj23, hj1, hj2, hj3, hj0⟩ := htr_eq j.val hj
  rw [hi123, hi12, hi13, hi23, hi1, hi2, hi3, hj123, hj12, hj13, hj23, hj1, hj2, hj3]
  have hm := hterm (trit x i.val) (trit h1 i.val) (trit h2 i.val) (trit h3 i.val)
                   (trit x j.val) (trit h1 j.val) (trit h2 j.val) (trit h3 j.val)
  rw [← hi0, ← hj0] at hm
  -- Factor out M i j via Nat.mul_add and Nat.mul_mod!
  have hfacL : M i j * ((trit x i.val + trit h1 i.val + trit h2 i.val + trit h3 i.val) % 3) *
                 ((trit x j.val + trit h1 j.val + trit h2 j.val + trit h3 j.val) % 3) +
               M i j * ((trit x i.val + trit h1 i.val) % 3) * ((trit x j.val + trit h1 j.val) % 3) +
               M i j * ((trit x i.val + trit h2 i.val) % 3) * ((trit x j.val + trit h2 j.val) % 3) +
               M i j * ((trit x i.val + trit h3 i.val) % 3) * ((trit x j.val + trit h3 j.val) % 3) =
               M i j * (((trit x i.val + trit h1 i.val + trit h2 i.val + trit h3 i.val) % 3) *
                 ((trit x j.val + trit h1 j.val + trit h2 j.val + trit h3 j.val) % 3) +
                 ((trit x i.val + trit h1 i.val) % 3) * ((trit x j.val + trit h1 j.val) % 3) +
                 ((trit x i.val + trit h2 i.val) % 3) * ((trit x j.val + trit h2 j.val) % 3) +
                 ((trit x i.val + trit h3 i.val) % 3) * ((trit x j.val + trit h3 j.val) % 3)) := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  have hfacR : M i j * ((trit x i.val + trit h1 i.val + trit h2 i.val) % 3) *
                 ((trit x j.val + trit h1 j.val + trit h2 j.val) % 3) +
               M i j * ((trit x i.val + trit h1 i.val + trit h3 i.val) % 3) *
                 ((trit x j.val + trit h1 j.val + trit h3 j.val) % 3) +
               M i j * ((trit x i.val + trit h2 i.val + trit h3 i.val) % 3) *
                 ((trit x j.val + trit h2 j.val + trit h3 j.val) % 3) +
               M i j * trit x i.val * trit x j.val =
               M i j * (((trit x i.val + trit h1 i.val + trit h2 i.val) % 3) *
                 ((trit x j.val + trit h1 j.val + trit h2 j.val) % 3) +
                 ((trit x i.val + trit h1 i.val + trit h3 i.val) % 3) *
                 ((trit x j.val + trit h1 j.val + trit h3 j.val) % 3) +
                 ((trit x i.val + trit h2 i.val + trit h3 i.val) % 3) *
                 ((trit x j.val + trit h2 j.val + trit h3 j.val) % 3) +
                 trit x i.val * trit x j.val) := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  rw [hfacL, hfacR, Nat.mul_mod, hm, ← Nat.mul_mod]

/-! ## Part 5: Singularity S5 (OP-21) — Dyadic Reciprocal-Sum Convergence (Erdős #3 vs #142) -/

/-- Exact dyadic block count c_m = |A cap [2^(m-1), 2^m)| for m >= 1. -/
def dyadicBlockCount (A : Nat → Bool) (m : Nat) : Nat :=
  (List.finRange (2 ^ (m - 1))).foldl (fun acc j =>
    acc + if A (2 ^ (m - 1) + j.val) then 1 else 0) 0

/-- Exact cleared-denominator reciprocal sum over [1, 2^M): sum_{n in [1, 2^M), A(n)} (L / n). -/
def clearedRecipSum (A : Nat → Bool) (L M : Nat) : Nat :=
  (List.finRange (2 ^ M - 1)).foldl (fun acc j =>
    acc + if A (j.val + 1) then L / (j.val + 1) else 0) 0

/-- Exact cleared-denominator reciprocal sum on dyadic block [2^(m-1), 2^m). -/
def clearedDyadicBlockSum (A : Nat → Bool) (L m : Nat) : Nat :=
  (List.finRange (2 ^ (m - 1))).foldl (fun acc j =>
    acc + if A (2 ^ (m - 1) + j.val) then L / (2 ^ (m - 1) + j.val) else 0) 0

/-- Explicit positive common multiple divisible by all n in [1, 2^M) AND all 2^(m-1) * m * (m+1) for 1 <= m <= M! -/
def dyadicCommonMult (M : Nat) : Nat :=
  natFact (2 ^ M) * natFact (M + 1) * natFact (M + 1) * 2 ^ M

theorem nat_dvd_natFact (k n : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ natFact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold natFact
    by_cases hkeq : k = n + 1
    · subst hkeq; exact ⟨natFact n, rfl⟩
    · obtain ⟨q, hq⟩ := ih (by omega)
      exact ⟨(n + 1) * q, by rw [hq]; ac_rfl⟩

theorem dyadicCommonMult_pos (M : Nat) : 0 < dyadicCommonMult M := by
  unfold dyadicCommonMult
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (natFact_pos _) (natFact_pos _)) (natFact_pos _)) (Nat.pow_pos (by omega))

theorem dyadicCommonMult_dvd_block (M m : Nat) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    2 ^ (m - 1) * (m * (m + 1)) ∣ dyadicCommonMult M := by
  have d1 : m ∣ natFact (M + 1) := nat_dvd_natFact m (M + 1) hm1 (by omega)
  have d2 : (m + 1) ∣ natFact (M + 1) := nat_dvd_natFact (m + 1) (M + 1) (by omega) (by omega)
  have d3 : 2 ^ (m - 1) ∣ 2 ^ M := by
    refine ⟨2 ^ (M - (m - 1)), ?_⟩
    rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨q1, hq1⟩ := d1
  obtain ⟨q2, hq2⟩ := d2
  obtain ⟨q3, hq3⟩ := d3
  refine ⟨natFact (2 ^ M) * q1 * q2 * q3, ?_⟩
  calc dyadicCommonMult M
      = natFact (2 ^ M) * natFact (M + 1) * natFact (M + 1) * 2 ^ M := rfl
    _ = natFact (2 ^ M) * (m * q1) * ((m + 1) * q2) * (2 ^ (m - 1) * q3) := by rw [← hq1, ← hq2, ← hq3]
    _ = 2 ^ (m - 1) * (m * (m + 1)) * (natFact (2 ^ M) * q1 * q2 * q3) := by ac_rfl

/-- Exact cleared-integer telescoping identity:
    sum_{m=1}^M L / (m * (m + 1)) + L / (M + 1) = L whenever m * (m + 1) | L for all 1 <= m <= M! -/
theorem s5_telescoping_cleared_exact (L M : Nat)
    (hdvd : ∀ m : Nat, 1 ≤ m → m ≤ M → m * (m + 1) ∣ L) :
    (List.finRange M).foldl (fun acc i => acc + L / ((i.val + 1) * (i.val + 2))) 0 +
      L / (M + 1) = L := by
  induction M with
  | zero => simp [Nat.div_one]
  | succ M ih =>
    have hsnoc : List.finRange (M + 1) = (List.finRange M).map Fin.castSucc ++ [Fin.last M] := by
      apply List.ext_getElem; · simp
      · intro idx h1 _
        simp only [List.getElem_finRange]
        by_cases hlt : idx < M
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · have heq : idx = M := by simp at h1; omega
          subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
    rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmap : ∀ (l : List (Fin M)) (a : Nat),
        (l.map Fin.castSucc).foldl (fun acc i => acc + L / ((i.val + 1) * (i.val + 2))) a =
        l.foldl (fun acc i => acc + L / ((i.val + 1) * (i.val + 2))) a := by
      intro l; induction l with
      | nil => intro a; rfl
      | cons hd tl ih' => intro a; simp only [List.map_cons, List.foldl_cons, Fin.val_castSucc]; exact ih' _
    rw [hmap, Fin.val_last]
    have hprev := ih (fun m h1 h2 => hdvd m h1 (by omega))
    obtain ⟨q, hq⟩ := hdvd (M + 1) (by omega) (Nat.le_refl _)
    have hq1 : L / ((M + 1) * (M + 2)) = q := by
      rw [hq, Nat.mul_div_cancel_left q (Nat.mul_pos (by omega) (by omega))]
    have hq2 : L / (M + 1) = (M + 2) * q := by
      have hre : L = (M + 1) * ((M + 2) * q) := by rw [hq]; ac_rfl
      rw [hre, Nat.mul_div_cancel_left _ (by omega)]
    have hq3 : L / (M + 2) = (M + 1) * q := by
      have hre : L = (M + 2) * ((M + 1) * q) := by rw [hq]; ac_rfl
      rw [hre, Nat.mul_div_cancel_left _ (by omega)]
    have htele : L / ((M + 1) * (M + 2)) + L / (M + 2) = L / (M + 1) := by
      rw [hq1, hq2, hq3]
      calc q + (M + 1) * q = 1 * q + (M + 1) * q := by rw [Nat.one_mul]
        _ = (1 + (M + 1)) * q := (Nat.add_mul ..).symm
        _ = (M + 2) * q := by congr 1; omega
    have hM2 : M + 1 + 1 = M + 2 := rfl
    rw [hM2]
    omega

/-- UNCONDITIONAL DYADIC RECIPROCAL-SUM CONVERGENCE THEOREM (S5 / OP-21 — Erdős #3 vs #142):
    For EVERY M >= 1, EVERY C >= 0, EVERY subset A : Nat -> Bool, and ANY common multiple L
    divisible by 2^(m-1) * m * (m + 1) for all 1 <= m <= M (e.g. L = dyadicCommonMult M > 0):
    If EVERY dyadic block [2^(m-1), 2^m) (1 <= m <= M) obeys the O(N / (log_2 N)^2) density bound
      |A cap [2^(m-1), 2^m)| * m * (m + 1) <= C * 2^(m-1),
    then the exact cleared-denominator partial reciprocal sum satisfies
      sum_{n in [1, 2^M), A(n)} (L / n) + C * (L / (M + 1)) <= C * L,
    i.e., EVERY finite partial sum sum_{n in A, n < 2^M} (1 / n) <= C * (1 - 1/(M + 1)) < C!
    Honest boundary: k = 3 reciprocal convergence follows from Bloom–Sisask (2020);
    k >= 4 (Erdős #3 general) and asymptotic r_k(N) = o(N / log N) (Erdős #142, $10K) remain OPEN worldwide. -/
theorem s5_dyadic_reciprocal_convergence (A : Nat → Bool) (C M L : Nat)
    (hdvd : ∀ m : Nat, 1 ≤ m → m ≤ M → 2 ^ (m - 1) * (m * (m + 1)) ∣ L)
    (hDensity : ∀ m : Nat, 1 ≤ m → m ≤ M →
      dyadicBlockCount A m * (m * (m + 1)) ≤ C * 2 ^ (m - 1)) :
    clearedRecipSum A L M + C * (L / (M + 1)) ≤ C * L := by
  -- Step 1: Decompose clearedRecipSum A L M = sum_{m=1}^M clearedDyadicBlockSum A L m!
  have hdecomp : ∀ K : Nat,
      clearedRecipSum A L K =
      (List.finRange K).foldl (fun acc i => acc + clearedDyadicBlockSum A L (i.val + 1)) 0 := by
    intro K
    induction K with
    | zero => rfl
    | succ K ihK =>
      have hsnoc : List.finRange (K + 1) = (List.finRange K).map Fin.castSucc ++ [Fin.last K] := by
        apply List.ext_getElem; · simp
        · intro idx h1 _
          simp only [List.getElem_finRange]
          by_cases hlt : idx < K
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have heq : idx = K := by simp at h1; omega
            subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
      rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.val_last]
      have hmap : ∀ (l : List (Fin K)) (a : Nat),
          (l.map Fin.castSucc).foldl (fun acc i => acc + clearedDyadicBlockSum A L (i.val + 1)) a =
          l.foldl (fun acc i => acc + clearedDyadicBlockSum A L (i.val + 1)) a := by
        intro l; induction l with
        | nil => intro a; rfl
        | cons hd tl ih' => intro a; simp only [List.map_cons, List.foldl_cons, Fin.val_castSucc]; exact ih' _
      rw [hmap, ← ihK]
      -- Split [1, 2^(K+1)) = [1, 2^K) ++ [2^K, 2^(K+1))!
      unfold clearedRecipSum clearedDyadicBlockSum
      have hpow : 2 ^ (K + 1) - 1 = (2 ^ K - 1) + 2 ^ K := by
        have hp : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ K := Nat.pow_pos (by omega)
        omega
      have hsplit : ∀ (a b : Nat) (f : Nat → Nat),
          (List.finRange (a + b)).foldl (fun acc j => acc + f j.val) 0 =
          (List.finRange a).foldl (fun acc j => acc + f j.val) 0 +
          (List.finRange b).foldl (fun acc j => acc + f (a + j.val)) 0 := by
        intro a b f
        have hfr : List.finRange (a + b) =
            (List.finRange a).map (fun j => ⟨j.val, by omega⟩) ++
            (List.finRange b).map (fun j => ⟨a + j.val, by have := j.isLt; omega⟩) := by
          apply List.ext_getElem; · simp
          · intro idx h1 _
            simp only [List.getElem_finRange]
            by_cases hlt : idx < a
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp; omega
        rw [hfr, List.foldl_append]
        have hm1 : ∀ (l : List (Fin a)) (s : Nat),
            (l.map (fun j : Fin a => (⟨j.val, by omega⟩ : Fin (a + b)))).foldl (fun acc j => acc + f j.val) s =
            l.foldl (fun acc j => acc + f j.val) s := by
          intro l; induction l with
          | nil => intro s; rfl
          | cons hd tl ih' => intro s; simp only [List.map_cons, List.foldl_cons]; exact ih' _
        have hm2 : ∀ (l : List (Fin b)) (s : Nat),
            (l.map (fun j : Fin b => (⟨a + j.val, by have := j.isLt; omega⟩ : Fin (a + b)))).foldl (fun acc j => acc + f j.val) s =
            l.foldl (fun acc j => acc + f (a + j.val)) s := by
          intro l; induction l with
          | nil => intro s; rfl
          | cons hd tl ih' => intro s; simp only [List.map_cons, List.foldl_cons]; exact ih' _
        rw [hm1, hm2]
        exact foldl_add_shift (List.finRange b) (fun j => f (a + j.val)) _
      rw [hpow, hsplit (2 ^ K - 1) (2 ^ K) (fun k => if A (k + 1) then L / (k + 1) else 0)]
      congr 1
      have hpos : 1 ≤ 2 ^ K := Nat.pow_pos (by omega)
      have hsub : K + 1 - 1 = K := by omega
      rw [hsub]
      have haux : ∀ (l : List (Fin (2 ^ K))) (s : Nat),
          l.foldl (fun acc j => acc + if A (2 ^ K - 1 + j.val + 1) then L / (2 ^ K - 1 + j.val + 1) else 0) s =
          l.foldl (fun acc j => acc + if A (2 ^ K + j.val) then L / (2 ^ K + j.val) else 0) s := by
        intro l; induction l with
        | nil => intro s; rfl
        | cons hd tl ih' =>
          intro s; simp only [List.foldl_cons]
          have heq : 2 ^ K - 1 + hd.val + 1 = 2 ^ K + hd.val := by omega
          rw [heq]; exact ih' _
      exact haux _ 0
  -- Step 2: On each block m in [1, M], clearedDyadicBlockSum A L m <= C * (L / (m * (m + 1)))!
  have hblock : ∀ m : Nat, 1 ≤ m → m ≤ M →
      clearedDyadicBlockSum A L m ≤ C * (L / (m * (m + 1))) := by
    intro m hm1 hmM
    -- Each term L / (2^(m-1) + j) <= L / 2^(m-1)!
    have hterm : clearedDyadicBlockSum A L m ≤ dyadicBlockCount A m * (L / 2 ^ (m - 1)) := by
      unfold clearedDyadicBlockSum dyadicBlockCount
      have haux : ∀ (l : List (Fin (2 ^ (m - 1)))) (s1 s2 : Nat),
          s1 ≤ s2 * (L / 2 ^ (m - 1)) →
          l.foldl (fun acc j => acc + if A (2 ^ (m - 1) + j.val) then L / (2 ^ (m - 1) + j.val) else 0) s1 ≤
          l.foldl (fun acc j => acc + if A (2 ^ (m - 1) + j.val) then 1 else 0) s2 * (L / 2 ^ (m - 1)) := by
        intro l; induction l with
        | nil => intro s1 s2 h; exact h
        | cons hd tl ih' =>
          intro s1 s2 h; simp only [List.foldl_cons]; apply ih'
          cases A (2 ^ (m - 1) + hd.val)
          · simpa using h
          · simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
            have hdiv_le : L / (2 ^ (m - 1) + hd.val) ≤ L / 2 ^ (m - 1) :=
              Nat.div_le_div_left (by omega) (Nat.pow_pos (by omega))
            omega
      exact haux _ 0 0 (by omega)
    obtain ⟨q, hq⟩ := hdvd m hm1 hmM
    have hdiv_pow : L / 2 ^ (m - 1) = m * (m + 1) * q := by
      have hre : L = 2 ^ (m - 1) * (m * (m + 1) * q) := by rw [hq]; ac_rfl
      rw [hre, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    have hdiv_mm : L / (m * (m + 1)) = 2 ^ (m - 1) * q := by
      have hre : L = (m * (m + 1)) * (2 ^ (m - 1) * q) := by rw [hq]; ac_rfl
      rw [hre, Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))]
    have hdens := hDensity m hm1 hmM
    have hmul := Nat.mul_le_mul_right q hdens
    calc clearedDyadicBlockSum A L m
        ≤ dyadicBlockCount A m * (L / 2 ^ (m - 1)) := hterm
      _ = dyadicBlockCount A m * (m * (m + 1)) * q := by rw [hdiv_pow]; ac_rfl
      _ ≤ C * 2 ^ (m - 1) * q := hmul
      _ = C * (L / (m * (m + 1))) := by rw [hdiv_mm]; ac_rfl
  -- Step 3: Sum over m = 1..M and telescope via s5_telescoping_cleared_exact!
  rw [hdecomp M]
  have hsum_le :
      (List.finRange M).foldl (fun acc i => acc + clearedDyadicBlockSum A L (i.val + 1)) 0 ≤
      C * (List.finRange M).foldl (fun acc i => acc + L / ((i.val + 1) * (i.val + 2))) 0 := by
    have haux : ∀ (l : List (Fin M)) (s1 s2 : Nat),
        s1 ≤ C * s2 →
        l.foldl (fun acc i => acc + clearedDyadicBlockSum A L (i.val + 1)) s1 ≤
        C * l.foldl (fun acc i => acc + L / ((i.val + 1) * (i.val + 2))) s2 := by
      intro l; induction l with
      | nil => intro s1 s2 h; exact h
      | cons hd tl ih' =>
        intro s1 s2 h; simp only [List.foldl_cons]; apply ih'
        have hb := hblock (hd.val + 1) (by omega) (by have := hd.isLt; omega)
        have hre : hd.val + 1 + 1 = hd.val + 2 := rfl
        rw [hre] at hb
        rw [Nat.mul_add]; omega
    exact haux (List.finRange M) 0 0 (by omega)
  have htele := s5_telescoping_cleared_exact L M (fun m h1 h2 => by
    obtain ⟨q, hq⟩ := hdvd m h1 h2
    exact ⟨2 ^ (m - 1) * q, by rw [hq]; ac_rfl⟩)
  have hmul_tele : C * ((List.finRange M).foldl (fun acc i => acc + L / ((i.val + 1) * (i.val + 2))) 0 + L / (M + 1)) = C * L :=
    congrArg (C * ·) htele
  rw [Nat.mul_add] at hmul_tele
  omega

end SingularitiesS1toS5
end CampaignV58
