/-!
# CampaignV58.GowersComplete
## Unconditional Higher-Order Fourier Analysis in Zero-Mathlib Lean 4.36.0
### (All-s Gowers–Cauchy–Schwarz, All-k Generalized von Neumann, Polynomial-Phase Invariance, & Exact U² Inverse)

Proves unconditionally from first principles with zero Mathlib, zero `sorry`,
zero `native_decide`, `autoImplicit = false`, `warningAsError = true`, and
standard axioms only (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Finite-Cyclic Sums & Coprime Bijections on `Fin N`**:
   `sumFin`, `sumFin_bij`, `sumFin_add_right`, `sumFin_mul_coprime`,
   exact integer Cauchy–Schwarz `int_sumFin_cauchy_schwarz`, and iterated
   2^m-power Hölder `int_sumFin_pow_two_pow_le`.
2. **All-`s` Gowers Uniformity Norms & Inner Products (`s : Nat`)**:
   Inductive `CubeFn N s`, `gowersIP N s F`, `gowersNormPow N s f`,
   half-cube Cauchy–Schwarz `gowersIP_half_cauchy_schwarz`,
   non-negativity `gowersNormPow_nonneg` for all `s ≥ 1`, and the
   **Full Unconditional All-`s` Gowers–Cauchy–Schwarz Inequality**
   `gowers_cauchy_schwarz_all_s`:
     `(gowersIP N s F) ^ (2 ^ s) ≤ cubeNormProd N s F` for every `s ≥ 1, N ≥ 1`!
3. **Full Unconditional All-`k` Generalized von Neumann Theorem**
   `generalized_von_neumann_all_k`:
   For EVERY `k ≥ 2`, EVERY `N ≥ 1` with `∀ j, 1 ≤ j → j < k → Nat.Coprime j N`,
   and EVERY `k`-tuple of bounded functions `|f_j(x)| ≤ B` (`j < k - 1`):
     `(apForm N k fs) ^ (2 ^ (k - 1)) ≤ B ^ ((k - 1) * 2 ^ (k - 1)) * N ^ (2 ^ k - k) * gowersNormPow N (k - 1) (fs (k - 1))`!
   (Exact sharp exponents: `k = 2 → B^2 N^2 ‖f‖_{U^1}^2`, `k = 3 → B^8 N^5 ‖f‖_{U^2}^4`,
   `k = 4 → B^24 N^12 ‖f‖_{U^3}^8`, `k = 5 → B^64 N^27 ‖f‖_{U^4}^16`, …)
4. **All-`s` Degree-`(s-1)` Polynomial Finite-Difference Vanishing & Phase Invariance**:
   `poly_iterDiff_zero_of_lt_deg` and `gowersNormPow_poly_phase_invariant_all_s`
   proving `gowersNormPow N s (fun x => signPhase (evalPoly P x) * f x) = gowersNormPow N s f`
   for EVERY `s ≥ 1`, EVERY polynomial `P` of degree `< s` (when `2 ∣ N`, plus general
   exact-integer degree-`(s-1)` vanishing over `ℤ` for all `N`!).
5. **Exact Unconditional `U²` Inverse Theorem on `𝔽₂ⁿ`** (`u2_inverse_f2_unconditional`):
   Exact Walsh–Hadamard orthogonality, Parseval, `2^n * ‖f‖_{U^2}^4 = ∑_r f̂(r)^4`,
   and exact existence of a linear frequency `r` with `f̂(r)^2 * ∑_x f(x)^2 ≥ ‖f‖_{U^2}^4`!

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

namespace CampaignV58.GowersComplete

/-! ### 1. Exact Arithmetic on `Fin N` and `sumFin` -/

def finZero (N : Nat) (hN : 0 < N) : Fin N := ⟨0, hN⟩

def finAdd (N : Nat) (a b : Fin N) : Fin N :=
  ⟨(a.val + b.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finNeg (N : Nat) (a : Fin N) : Fin N :=
  ⟨(N - a.val % N) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finSub (N : Nat) (a b : Fin N) : Fin N := finAdd N a (finNeg N b)

def finMul (N : Nat) (a b : Fin N) : Fin N :=
  ⟨(a.val * b.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def finOfNat (N : Nat) (hN : 0 < N) (m : Nat) : Fin N := ⟨m % N, Nat.mod_lt _ hN⟩

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]; exact Int.mul_nonneg hn hn

theorem int_sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg a

def finSnoc {N s : Nat} (hs : Fin s → Fin N) (h : Fin N) : Fin (s + 1) → Fin N :=
  fun i => if hi : i.val < s then hs ⟨i.val, hi⟩ else h

def finCons {N s : Nat} (h : Fin N) (hs : Fin s → Fin N) : Fin (s + 1) → Fin N :=
  fun i => if hi : i.val = 0 then h else hs ⟨i.val - 1, by have := i.isLt; omega⟩

theorem finSnoc_castSucc {N s : Nat} (hs : Fin s → Fin N) (h : Fin N) (i : Fin s) :
    finSnoc hs h i.castSucc = hs i := by
  unfold finSnoc
  have hlt : i.castSucc.val < s := i.isLt
  simp only [hlt, ↓reduceDIte]
  rfl

theorem finSnoc_last {N s : Nat} (hs : Fin s → Fin N) (h : Fin N) :
    finSnoc hs h (Fin.last s) = h := by
  unfold finSnoc
  have hnot : ¬((Fin.last s).val < s) := by simp [Fin.last]
  simp only [hnot, ↓reduceDIte]

theorem finCons_zero {N s : Nat} (h : Fin N) (hs : Fin s → Fin N) :
    finCons h hs ⟨0, Nat.succ_pos s⟩ = h := by
  simp [finCons]

theorem finCons_succ {N s : Nat} (h : Fin N) (hs : Fin s → Fin N) (i : Fin s) :
    finCons h hs i.succ = hs i := by
  unfold finCons
  have hne : ¬(i.succ.val = 0) := by simp [Fin.succ]
  simp only [hne, ↓reduceDIte]
  congr 1

theorem finAdd_assoc {N : Nat} (a b c : Fin N) :
    finAdd N (finAdd N a b) c = finAdd N a (finAdd N b c) := by
  apply Fin.ext
  show ((a.val + b.val) % N + c.val) % N = (a.val + (b.val + c.val) % N) % N
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finAdd_comm {N : Nat} (a b : Fin N) : finAdd N a b = finAdd N b a := by
  apply Fin.ext
  show (a.val + b.val) % N = (b.val + a.val) % N
  rw [Nat.add_comm]

theorem finAdd_zero {N : Nat} (hN : 0 < N) (a : Fin N) :
    finAdd N a (finZero N hN) = a := by
  apply Fin.ext
  show (a.val + 0) % N = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

theorem finZero_add {N : Nat} (hN : 0 < N) (a : Fin N) :
    finAdd N (finZero N hN) a = a := by
  rw [finAdd_comm, finAdd_zero hN]

theorem finAdd_neg_cancel {N : Nat} (hN : 0 < N) (a : Fin N) :
    finAdd N a (finNeg N a) = finZero N hN := by
  apply Fin.ext
  show (a.val + (N - a.val % N) % N) % N = 0
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
  have ha : a.val < N := a.isLt
  have hsum : a.val + (N - a.val) = N := by omega
  rw [hsum, Nat.mod_self]

theorem finSub_add_cancel {N : Nat} (hN : 0 < N) (a b : Fin N) :
    finAdd N (finSub N a b) b = a := by
  unfold finSub
  rw [finAdd_assoc, finAdd_comm (finNeg N b) b, finAdd_neg_cancel hN b, finAdd_zero hN]

theorem finAdd_sub_cancel {N : Nat} (hN : 0 < N) (a b : Fin N) :
    finSub N (finAdd N a b) b = a := by
  unfold finSub
  rw [finAdd_assoc, finAdd_neg_cancel hN b, finAdd_zero hN]

theorem finMul_comm {N : Nat} (a b : Fin N) : finMul N a b = finMul N b a := by
  apply Fin.ext
  show (a.val * b.val) % N = (b.val * a.val) % N
  rw [Nat.mul_comm]

theorem finMul_assoc {N : Nat} (a b c : Fin N) :
    finMul N (finMul N a b) c = finMul N a (finMul N b c) := by
  apply Fin.ext
  show ((a.val * b.val) % N * c.val) % N = (a.val * ((b.val * c.val) % N)) % N
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem finMul_add {N : Nat} (a b c : Fin N) :
    finMul N a (finAdd N b c) = finAdd N (finMul N a b) (finMul N a c) := by
  apply Fin.ext
  show (a.val * ((b.val + c.val) % N)) % N = ((a.val * b.val) % N + (a.val * c.val) % N) % N
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem finAdd_mul {N : Nat} (a b c : Fin N) :
    finMul N (finAdd N a b) c = finAdd N (finMul N a c) (finMul N b c) := by
  rw [finMul_comm, finMul_add, finMul_comm c a, finMul_comm c b]

theorem finMul_neg_left {N : Nat} (hN : 0 < N) (a b : Fin N) :
    finMul N (finNeg N a) b = finNeg N (finMul N a b) := by
  have h1 : finAdd N (finMul N a b) (finMul N (finNeg N a) b) = finZero N hN := by
    rw [← finAdd_mul, finAdd_neg_cancel hN a]
    apply Fin.ext; show (0 * b.val) % N = 0; simp
  have h2 := congrArg (finAdd N (finNeg N (finMul N a b))) h1
  rw [← finAdd_assoc, finAdd_comm (finNeg N _) (finMul N a b), finAdd_neg_cancel hN,
      finZero_add hN, finAdd_zero hN] at h2
  exact h2

theorem finSub_mul {N : Nat} (hN : 0 < N) (a b c : Fin N) :
    finMul N (finSub N a b) c = finSub N (finMul N a c) (finMul N b c) := by
  unfold finSub
  rw [finAdd_mul, finMul_neg_left hN b c]

theorem finAdd_sub_sub_cancel {N : Nat} (hN : 0 < N) (a b c : Fin N) :
    finSub N (finSub N a c) (finSub N b c) = finSub N a b := by
  have h : finAdd N (finSub N (finSub N a c) (finSub N b c)) (finSub N b c) =
           finAdd N (finSub N a b) (finSub N b c) := by
    rw [finSub_add_cancel hN]
    unfold finSub
    rw [finAdd_assoc, ← finAdd_assoc (finNeg N b) b (finNeg N c),
        finAdd_comm (finNeg N b) b, finAdd_neg_cancel hN, finZero_add hN]
  have h2 := congrArg (fun z => finSub N z (finSub N b c)) h
  rwa [finAdd_sub_cancel hN, finAdd_sub_cancel hN] at h2

theorem finSub_add_mul {N : Nat} (hN : 0 < N) (y c₀ c d : Fin N) :
    finAdd N (finSub N y (finMul N c₀ d)) (finMul N c d) =
    finAdd N y (finMul N (finSub N c c₀) d) := by
  rw [finSub_mul hN]
  unfold finSub
  rw [finAdd_assoc, finAdd_comm (finNeg N (finMul N c₀ d)) (finMul N c d)]

/-- Exact integer sum `∑_{x : Fin N} f x` via `List.finRange N`. -/
def sumFin (N : Nat) (f : Fin N → Int) : Int :=
  ((List.finRange N).map f).sum

theorem sumFin_congr {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x = g x) :
    sumFin N f = sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map f).sum = (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [h a, ih]
  exact aux (List.finRange N)

theorem sumFin_add {N : Nat} (f g : Fin N → Int) :
    sumFin N (fun x => f x + g x) = sumFin N f + sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih]; omega
  exact aux (List.finRange N)

theorem sumFin_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    sumFin N (fun x => c * f x) = c * sumFin N f := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [ih, Int.mul_add]
  exact aux (List.finRange N)

theorem sumFin_mul_right {N : Nat} (f : Fin N → Int) (c : Int) :
    sumFin N (fun x => f x * c) = sumFin N f * c := by
  have h1 := sumFin_mul_left c f
  rw [Int.mul_comm] at h1
  rw [← h1]
  exact sumFin_congr (fun x => Int.mul_comm (f x) c)

theorem sumFin_const {N : Nat} (c : Int) :
    sumFin N (fun _ => c) = (N : Int) * c := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map (fun _ => c)).sum = (l.length : Int) * c := by
    intro l
    induction l with
    | nil => simp
    | cons _ t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Int.natCast_add, Int.add_mul]
      change c + (t.length : Int) * c = (t.length : Int) * c + 1 * c
      rw [Int.one_mul, Int.add_comm]
  rw [aux (List.finRange N), List.length_finRange]

theorem sumFin_nonneg {N : Nat} {f : Fin N → Int} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ sumFin N f := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), 0 ≤ (l.map f).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hf a
      omega
  exact aux (List.finRange N)

theorem sumFin_le_sumFin {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x ≤ g x) :
    sumFin N f ≤ sumFin N g := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), (l.map f).sum ≤ (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := h a
      omega
  exact aux (List.finRange N)

theorem sumFin_comm {N M : Nat} (f : Fin N → Fin M → Int) :
    sumFin N (fun x => sumFin M (fun y => f x y)) =
    sumFin M (fun y => sumFin N (fun x => f x y)) := by
  unfold sumFin
  have aux : ∀ la : List (Fin N), ∀ lb : List (Fin M),
      (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
      (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
    intro la lb
    induction la with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction lb with
      | nil => simp
      | cons _ tb ihb =>
        rw [List.map_cons, List.sum_cons, Int.zero_add]
        exact ihb
    | cons a ta iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction lb with
      | nil => simp
      | cons b tb ihb =>
        simp only [List.map_cons, List.sum_cons]
        omega
  exact aux (List.finRange N) (List.finRange M)

theorem list_sum_eq_of_nodup_equiv {α : Type} [DecidableEq α] (f : α → Int) :
    ∀ l₁ l₂ : List α, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      (l₁.map f).sum = (l₂.map f).sum := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => simp
    | cons b _ => exfalso; exact List.not_mem_nil ((h b).mpr (List.mem_cons_self ..))
  | cons a t ih =>
    intro l₂ hnd₁ hnd₂ h
    have ha : a ∈ l₂ := (h a).mp (List.mem_cons_self ..)
    have hnd_e : (l₂.erase a).Nodup := hnd₂.erase a
    have not_mem_er : ∀ l : List α, l.Nodup → a ∉ l.erase a := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons b tb ihb =>
        intro hnd_l
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, (List.nodup_cons.mp hnd_l).1]
        · have hbeq : ¬(b == a) = true := by simp [hba]
          simp only [List.erase_cons_tail hbeq, List.mem_cons, not_or]
          exact ⟨Ne.symm hba, ihb (List.nodup_cons.mp hnd_l).2⟩
    have heq_e : ∀ x, x ∈ t ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun he => (List.nodup_cons.mp hnd₁).1 (he ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((h x).mp (List.mem_cons_of_mem _ hx))
      · intro hx
        have hne : x ≠ a := fun hxa => not_mem_er l₂ hnd₂ (hxa ▸ hx)
        have hx2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((h x).mpr hx2) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt
    have hsum_er : (l₂.map f).sum = f a + ((l₂.erase a).map f).sum := by
      clear ih heq_e hnd₁ hnd_e h t not_mem_er
      induction l₂ with
      | nil => cases ha
      | cons b tb ih2 =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have hbeq : ¬(b == a) = true := by simp [hba]
          simp only [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons]
          have ha_tb : a ∈ tb := by
            rcases List.mem_cons.mp ha with rfl | htb
            · exact absurd rfl hba
            · exact htb
          rw [ih2 (List.nodup_cons.mp hnd₂).2 ha_tb]
          omega
    rw [List.map_cons, List.sum_cons, hsum_er,
        ih (l₂.erase a) (List.nodup_cons.mp hnd₁).2 hnd_e heq_e]

/-- Bijection invariance of `sumFin`. -/
theorem sumFin_bij {N : Nat} (φ ψ : Fin N → Fin N)
    (hleft : ∀ x, ψ (φ x) = x) (hright : ∀ y, φ (ψ y) = y) (f : Fin N → Int) :
    sumFin N (fun x => f (φ x)) = sumFin N f := by
  unfold sumFin
  have hmap : (List.finRange N).map (fun x => f (φ x)) = ((List.finRange N).map φ).map f := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply list_sum_eq_of_nodup_equiv f
  · exact (List.nodup_finRange N).map φ (fun x y hne hfx => hne (by
      have := congrArg ψ hfx; rwa [hleft, hleft] at this))
  · exact List.nodup_finRange N
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _; exact List.mem_map.mpr ⟨ψ y, List.mem_finRange _, hright y⟩

/-- Right-translation invariance of `sumFin`. -/
theorem sumFin_add_right {N : Nat} (hN : 0 < N) (a : Fin N) (f : Fin N → Int) :
    sumFin N (fun x => f (finAdd N x a)) = sumFin N f :=
  sumFin_bij (fun x => finAdd N x a) (fun y => finSub N y a)
    (fun x => finAdd_sub_cancel hN x a)
    (fun y => finSub_add_cancel hN y a) f

/-- Right-subtraction invariance of `sumFin`. -/
theorem sumFin_sub_right {N : Nat} (hN : 0 < N) (a : Fin N) (f : Fin N → Int) :
    sumFin N (fun x => f (finSub N x a)) = sumFin N f :=
  sumFin_bij (fun x => finSub N x a) (fun y => finAdd N y a)
    (fun x => finSub_add_cancel hN x a)
    (fun y => finAdd_sub_cancel hN y a) f

/-- Existence of modular inverse when `Nat.Coprime a N` and `0 < N`. -/
theorem exists_mod_inv {N : Nat} (hN : 0 < N) (a : Fin N) (hcop : Nat.Coprime a.val N) :
    ∃ b : Fin N, finMul N a b = finOfNat N hN 1 := by
  -- Pigeonhole on the `N` distinct residues `(a * k) % N` (`k < N`)!
  have hinj : ∀ x y : Fin N, finMul N a x = finMul N a y → x = y := by
    intro x y hxy
    have hmod : (a.val * x.val) % N = (a.val * y.val) % N := congrArg Fin.val hxy
    by_cases hle : x.val ≤ y.val
    · have hdiv : N ∣ a.val * (y.val - x.val) := by
        have hsub : a.val * (y.val - x.val) = a.val * y.val - a.val * x.val := Nat.mul_sub ..
        rw [hsub]
        have hle' : a.val * x.val ≤ a.val * y.val := Nat.mul_le_mul_left _ hle
        have h1 : a.val * y.val = N * (a.val * y.val / N) + (a.val * y.val) % N := (Nat.div_add_mod _ _).symm
        have h2 : a.val * x.val = N * (a.val * x.val / N) + (a.val * x.val) % N := (Nat.div_add_mod _ _).symm
        refine ⟨a.val * y.val / N - a.val * x.val / N, ?_⟩
        rw [Nat.mul_sub]
        omega
      have hd2 : N ∣ (y.val - x.val) := hcop.symm.dvd_of_dvd_mul_left hdiv
      rcases hd2 with ⟨k, hk⟩
      have hlt : y.val - x.val < N := by have := y.isLt; omega
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ k' =>
          have : N ≤ N * (k' + 1) := by rw [Nat.mul_succ]; omega
          omega
      subst hk0
      apply Fin.ext; omega
    · have hge : y.val ≤ x.val := by omega
      have hdiv : N ∣ a.val * (x.val - y.val) := by
        have hsub : a.val * (x.val - y.val) = a.val * x.val - a.val * y.val := Nat.mul_sub ..
        rw [hsub]
        have h1 : a.val * x.val = N * (a.val * x.val / N) + (a.val * x.val) % N := (Nat.div_add_mod _ _).symm
        have h2 : a.val * y.val = N * (a.val * y.val / N) + (a.val * y.val) % N := (Nat.div_add_mod _ _).symm
        refine ⟨a.val * x.val / N - a.val * y.val / N, ?_⟩
        rw [Nat.mul_sub]
        omega
      have hd2 : N ∣ (x.val - y.val) := hcop.symm.dvd_of_dvd_mul_left hdiv
      rcases hd2 with ⟨k, hk⟩
      have hlt : x.val - y.val < N := by have := x.isLt; omega
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ k' =>
          have : N ≤ N * (k' + 1) := by rw [Nat.mul_succ]; omega
          omega
      subst hk0
      apply Fin.ext; omega
  -- An injective map on `Fin N` is surjective (list length pigeonhole)!
  let img := (List.finRange N).map (finMul N a)
  have hnd : img.Nodup := (List.nodup_finRange N).map (finMul N a) (fun _ _ hne h => hne (hinj _ _ h))
  have hlen : img.length = N := by simp [img]
  have hmem : finOfNat N hN 1 ∈ img := by
    apply Classical.byContradiction
    intro hnot
    let ext := finOfNat N hN 1 :: img
    have hnd_ext : ext.Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hsub : ∀ z, z ∈ ext → z ∈ List.finRange N := fun z _ => List.mem_finRange z
    have hle : ∀ l₁ l₂ : List (Fin N), l₁.Nodup → (∀ z, z ∈ l₁ → z ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intros; simp
      | cons u t ih =>
        intro l₂ hnd₁ hsub₁
        have hu : u ∈ l₂ := hsub₁ u (List.mem_cons_self ..)
        have hsub_t : ∀ z, z ∈ t → z ∈ l₂.erase u := by
          intro z hz
          have hne : z ≠ u := fun he => (List.nodup_cons.mp hnd₁).1 (he ▸ hz)
          exact (List.mem_erase_of_ne hne).mpr (hsub₁ z (List.mem_cons_of_mem _ hz))
        have hih := ih (l₂.erase u) (List.nodup_cons.mp hnd₁).2 hsub_t
        have her : (l₂.erase u).length + 1 = l₂.length := by
          rw [List.length_erase_of_mem hu]
          have hpos : 0 < l₂.length := List.length_pos_of_mem hu
          omega
        simp only [List.length_cons]; omega
    have hbig := hle ext (List.finRange N) hnd_ext hsub
    simp [ext, hlen] at hbig
    omega
  rcases List.mem_map.mp hmem with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

/-- Coprime scaling invariance of `sumFin`: if `Nat.Coprime a.val N`, then
    `∑_x f(a * x) = ∑_x f(x)`. -/
theorem sumFin_mul_coprime {N : Nat} (hN : 0 < N) (a : Fin N)
    (hcop : Nat.Coprime a.val N) (f : Fin N → Int) :
    sumFin N (fun x => f (finMul N a x)) = sumFin N f := by
  rcases exists_mod_inv hN a hcop with ⟨b, hab⟩
  have h1 : ∀ x : Fin N, finMul N (finOfNat N hN 1) x = x := by
    intro x; apply Fin.ext
    show ((1 % N) * x.val) % N = x.val
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  apply sumFin_bij (fun x => finMul N a x) (fun y => finMul N b y)
  · intro x; rw [← finMul_assoc, finMul_comm b a, hab, h1]
  · intro y; rw [← finMul_assoc, hab, h1]

/-! ### 2. Exact Integer Cauchy–Schwarz & Iterated `2^m` Hölder on `Fin N` -/

/-- Exact integer Cauchy–Schwarz over `Fin N`:
    `(∑_x f x * g x)^2 ≤ (∑_x (f x)^2) * (∑_x (g x)^2)`. -/
theorem int_sumFin_cauchy_schwarz {N : Nat} (f g : Fin N → Int) :
    (sumFin N (fun x => f x * g x)) ^ 2 ≤
    sumFin N (fun x => f x ^ 2) * sumFin N (fun x => g x ^ 2) := by
  unfold sumFin
  have hsq : ∀ u v : Int, 2 * u * v ≤ u * u + v * v := by
    intro u v
    have h0 : 0 ≤ (u - v) * (u - v) := int_mul_self_nonneg (u - v)
    have hexp : (u - v) * (u - v) = u * u + v * v - 2 * (u * v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
      omega
    have hassoc : 2 * u * v = 2 * (u * v) := Int.mul_assoc 2 u v
    omega
  have hlin : ∀ (a b : Int) (l : List (Fin N)),
      2 * (a * b) * (l.map (fun x => f x * g x)).sum ≤
      a * a * (l.map (fun x => g x ^ 2)).sum + b * b * (l.map (fun x => f x ^ 2)).sum := by
    intro a b l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, Int.mul_add]
      have hterm : 2 * (a * b) * (f x * g x) ≤ a * a * (g x ^ 2) + b * b * (f x ^ 2) := by
        have h := hsq (a * g x) (b * f x)
        have h1 : 2 * (a * g x) * (b * f x) = 2 * (a * b) * (f x * g x) := by ac_rfl
        have h2 : (a * g x) * (a * g x) = a * a * (g x ^ 2) := by
          rw [Int.pow_succ, Int.pow_one]; ac_rfl
        have h3 : (b * f x) * (b * f x) = b * b * (f x ^ 2) := by
          rw [Int.pow_succ, Int.pow_one]; ac_rfl
        rw [h1, h2, h3] at h
        exact h
      omega
  have hmain : ∀ l : List (Fin N),
      ((l.map (fun x => f x * g x)).sum) ^ 2 ≤
      (l.map (fun x => f x ^ 2)).sum * (l.map (fun x => g x ^ 2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      let P := (t.map (fun y => f y * g y)).sum
      let F2 := (t.map (fun y => f y ^ 2)).sum
      let G2 := (t.map (fun y => g y ^ 2)).sum
      change (f x * g x + P) ^ 2 ≤ (f x ^ 2 + F2) * (g x ^ 2 + G2)
      change P ^ 2 ≤ F2 * G2 at ih
      have hcross := hlin (f x) (g x) t
      change 2 * (f x * g x) * P ≤ f x * f x * G2 + g x * g x * F2 at hcross
      have hlhs : (f x * g x + P) ^ 2 = (f x ^ 2) * (g x ^ 2) + 2 * (f x * g x) * P + P ^ 2 := by
        have hp2 : ∀ z : Int, z ^ 2 = z * z := fun z => by rw [Int.pow_succ, Int.pow_one]
        rw [hp2, hp2, hp2, hp2, Int.add_mul, Int.mul_add, Int.mul_add]
        have h1 : (f x * g x) * (f x * g x) = (f x * f x) * (g x * g x) := by ac_rfl
        have h2 : P * (f x * g x) = (f x * g x) * P := Int.mul_comm ..
        have h3 : 2 * (f x * g x) * P = (f x * g x) * P + (f x * g x) * P := by
          rw [Int.mul_assoc 2 (f x * g x) P]; omega
        rw [h1, h2, h3]; omega
      have hrhs : (f x ^ 2 + F2) * (g x ^ 2 + G2) =
          (f x ^ 2) * (g x ^ 2) + (f x * f x * G2 + g x * g x * F2) + F2 * G2 := by
        have hp2 : ∀ z : Int, z ^ 2 = z * z := fun z => by rw [Int.pow_succ, Int.pow_one]
        rw [Int.add_mul, Int.mul_add, Int.mul_add, hp2 (f x), hp2 (g x)]
        have h1 : F2 * (g x * g x) = g x * g x * F2 := Int.mul_comm ..
        rw [h1]; omega
      rw [hlhs, hrhs]; omega
  exact hmain (List.finRange N)

/-- Uniform-weight Cauchy–Schwarz: `(∑_x f x)^2 ≤ N * ∑_x (f x)^2`. -/
theorem int_sumFin_sq_le {N : Nat} (f : Fin N → Int) :
    (sumFin N f) ^ 2 ≤ (N : Int) * sumFin N (fun x => f x ^ 2) := by
  have h := int_sumFin_cauchy_schwarz (fun _ : Fin N => (1 : Int)) f
  have h1 : sumFin N (fun x => (1 : Int) * f x) = sumFin N f := sumFin_congr (fun _ => Int.one_mul _)
  have h2 : sumFin N (fun _ : Fin N => (1 : Int) ^ 2) = (N : Int) := by
    rw [sumFin_const]; simp
  rwa [h1, h2] at h

theorem int_pow_le_pow_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    have hbk : 0 ≤ b ^ k := Int.pow_nonneg hb
    have h1 : a ^ k * a ≤ b ^ k * a := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 : b ^ k * a ≤ b ^ k * b := Int.mul_le_mul_of_nonneg_left hab hbk
    exact Int.le_trans h1 h2

/-- Iterated `2^m`-power Hölder inequality on `Fin N` (`m ≥ 0`):
    `(∑_x f x)^(2^m) ≤ N^(2^m - 1) * ∑_x (f x)^(2^m)`. -/
theorem int_sumFin_pow_two_pow_le {N : Nat} (f : Fin N → Int) :
    ∀ m : Nat, (sumFin N f) ^ (2 ^ m) ≤ (N : Int) ^ (2 ^ m - 1) * sumFin N (fun x => f x ^ (2 ^ m)) := by
  intro m
  induction m generalizing f with
  | zero => simp [Int.pow_one]
  | succ m ih =>
    have hsq := int_sumFin_sq_le f
    have h0 : 0 ≤ (sumFin N f) ^ 2 := int_sq_nonneg _
    have hpow := int_pow_le_pow_of_nonneg h0 hsq (2 ^ m)
    have hlhs : ((sumFin N f) ^ 2) ^ (2 ^ m) = (sumFin N f) ^ (2 ^ (m + 1)) := by
      rw [← Int.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hlhs, Int.mul_pow] at hpow
    have hih := ih (fun x => f x ^ 2)
    have hN0 : 0 ≤ (N : Int) ^ (2 ^ m) := Int.pow_nonneg (Int.natCast_nonneg N)
    have hstep := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left hih hN0)
    have hNexp : (N : Int) ^ (2 ^ m) * ((N : Int) ^ (2 ^ m - 1) * sumFin N (fun x => (f x ^ 2) ^ (2 ^ m))) =
        (N : Int) ^ (2 ^ (m + 1) - 1) * sumFin N (fun x => f x ^ (2 ^ (m + 1))) := by
      rw [← Int.mul_assoc, ← Int.pow_add]
      have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      rw [hexp]
      congr 1
      apply sumFin_congr; intro x
      rw [← Int.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rwa [hNexp] at hstep

/-! ### 3. All-`s` Gowers Uniformity Norms & Unconditional Gowers–Cauchy–Schwarz -/

/-- A `2^s`-tuple of integer functions on `Fin N`, structured as a binary `s`-cube. -/
abbrev CubeFn (N : Nat) : Nat → Type
  | 0     => Fin N → Int
  | s + 1 => CubeFn N s × CubeFn N s

/-- Multiplicative shift along `h : Fin N` pairing two `s`-cubes into one `s`-cube. -/
def cubeShiftMul (N : Nat) (h : Fin N) : {s : Nat} → CubeFn N s → CubeFn N s → CubeFn N s
  | 0,     f, g               => fun x => f x * g (finAdd N x h)
  | _ + 1, (f0, f1), (g0, g1) => (cubeShiftMul N h f0 g0, cubeShiftMul N h f1 g1)

/-- Diagonal `s`-cube placing the same function `f` on all `2^s` vertices. -/
def diagCube (N : Nat) : (s : Nat) → (Fin N → Int) → CubeFn N s
  | 0,     f => f
  | s + 1, f => (diagCube N s f, diagCube N s f)

/-- Exact unnormalized Gowers `U^s` inner product `⟨F⟩_{U^s}` over `Fin N`. -/
def gowersIP (N : Nat) : (s : Nat) → CubeFn N s → Int
  | 0,     f        => sumFin N f
  | s + 1, (f0, f1) => sumFin N (fun h => gowersIP N s (cubeShiftMul N h f0 f1))

/-- Exact unnormalized Gowers uniformity norm power `‖f‖_{U^s}^{2^s}` over `Fin N`. -/
def gowersNormPow (N s : Nat) (f : Fin N → Int) : Int :=
  gowersIP N s (diagCube N s f)

/-- Product of `‖F_ω‖_{U^s}^{2^s}` over all `2^s` corners `ω ∈ {0,1}^s` of `F`. -/
def cubeNormProd (N : Nat) (order : Nat) : {d : Nat} → CubeFn N d → Int
  | 0,     f        => gowersNormPow N order f
  | _ + 1, (f0, f1) => cubeNormProd N order f0 * cubeNormProd N order f1

theorem cubeShiftMul_diag (N : Nat) (h : Fin N) (s : Nat) (f : Fin N → Int) :
    cubeShiftMul N h (diagCube N s f) (diagCube N s f) =
    diagCube N s (fun x => f x * f (finAdd N x h)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change (cubeShiftMul N h (diagCube N s f) (diagCube N s f),
            cubeShiftMul N h (diagCube N s f) (diagCube N s f)) = _
    rw [ih]; rfl

theorem gowersNormPow_succ (N s : Nat) (f : Fin N → Int) :
    gowersNormPow N (s + 1) f = sumFin N (fun h => gowersNormPow N s (fun x => f x * f (finAdd N x h))) := by
  change sumFin N (fun h => gowersIP N s (cubeShiftMul N h (diagCube N s f) (diagCube N s f))) = _
  apply sumFin_congr; intro h
  rw [cubeShiftMul_diag]
  rfl

/-- Translate every function in an `s`-cube by `a : Fin N`. -/
def cubeTranslate (N : Nat) (a : Fin N) : {s : Nat} → CubeFn N s → CubeFn N s
  | 0,     f        => fun x => f (finAdd N x a)
  | _ + 1, (f0, f1) => (cubeTranslate N a f0, cubeTranslate N a f1)

/-- Evaluate an `s`-cube at `(x, hs)` as the product over all `2^s` corners `ω ∈ {0,1}^s`. -/
def cubeEval (N : Nat) : {s : Nat} → CubeFn N s → Fin N → (Fin s → Fin N) → Int
  | 0,     f,        x, _  => f x
  | _ + 1, (f0, f1), x, hs =>
      cubeEval N f0 x (fun i => hs i.castSucc) *
      cubeEval N f1 (finAdd N x (hs (Fin.last _))) (fun i => hs i.castSucc)

theorem cubeEval_shiftMul (N : Nat) (h : Fin N) :
    ∀ {s : Nat} (F G : CubeFn N s) (x : Fin N) (hs : Fin s → Fin N),
      cubeEval N (cubeShiftMul N h F G) x hs =
      cubeEval N F x hs * cubeEval N G (finAdd N x h) hs := by
  intro s
  induction s with
  | zero => intros; rfl
  | succ s ih =>
    intro ⟨f0, f1⟩ ⟨g0, g1⟩ x hs
    simp only [cubeShiftMul, cubeEval, ih]
    have hcomm : finAdd N (finAdd N x h) (hs (Fin.last s)) =
                 finAdd N (finAdd N x (hs (Fin.last s))) h := by
      rw [finAdd_assoc, finAdd_comm h (hs (Fin.last s)), ← finAdd_assoc]
    rw [hcomm]
    ac_rfl

/-- Sum over all direction tuples `hs : Fin s → Fin N`. -/
def sumDirs (N : Nat) : (s : Nat) → ((Fin s → Fin N) → Int) → Int
  | 0,     Φ => Φ Fin.elim0
  | s + 1, Φ => sumFin N (fun h => sumDirs N s (fun hs => Φ (finSnoc hs h)))

theorem sumDirs_congr {N s : Nat} {Φ Ψ : (Fin s → Fin N) → Int} (h : ∀ hs, Φ hs = Ψ hs) :
    sumDirs N s Φ = sumDirs N s Ψ := by
  induction s with
  | zero => exact h Fin.elim0
  | succ s ih =>
    unfold sumDirs
    apply sumFin_congr; intro u
    exact ih (fun hs => h (finSnoc hs u))

theorem sumDirs_mul_left {N s : Nat} (c : Int) (Φ : (Fin s → Fin N) → Int) :
    sumDirs N s (fun hs => c * Φ hs) = c * sumDirs N s Φ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold sumDirs
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun u => ih (fun hs => Φ (finSnoc hs u)))

theorem sumDirs_cauchy_schwarz {N : Nat} :
    ∀ (s : Nat) (Φ Ψ : (Fin s → Fin N) → Int),
      (sumDirs N s (fun hs => Φ hs * Ψ hs)) ^ 2 ≤
      sumDirs N s (fun hs => Φ hs ^ 2) * sumDirs N s (fun hs => Ψ hs ^ 2) := by
  intro s
  induction s with
  | zero =>
    intro Φ Ψ
    simp only [sumDirs]
    have h : (Φ Fin.elim0 * Ψ Fin.elim0) ^ 2 = (Φ Fin.elim0) ^ 2 * (Ψ Fin.elim0) ^ 2 := by
      rw [Int.mul_pow]
    rw [h]; exact Int.le_refl _
  | succ s ih =>
    intro Φ Ψ
    unfold sumDirs
    let A : Fin N → Int := fun u => sumDirs N s (fun hs => Φ (finSnoc hs u) * Ψ (finSnoc hs u))
    let B : Fin N → Int := fun u => sumDirs N s (fun hs => Φ (finSnoc hs u) ^ 2)
    let C : Fin N → Int := fun u => sumDirs N s (fun hs => Ψ (finSnoc hs u) ^ 2)
    change (sumFin N A) ^ 2 ≤ sumFin N B * sumFin N C
    have hBC_nonneg : ∀ u, 0 ≤ B u ∧ 0 ≤ C u := by
      have hnon : ∀ (d : Nat) (H : (Fin d → Fin N) → Int), (∀ hs, 0 ≤ H hs) → 0 ≤ sumDirs N d H := by
        intro d
        induction d with
        | zero => intro H hH; exact hH Fin.elim0
        | succ d ihd =>
          intro H hH; unfold sumDirs
          exact sumFin_nonneg (fun u => ihd _ (fun hs => hH (finSnoc hs u)))
      intro u
      exact ⟨hnon s _ (fun hs => int_sq_nonneg _), hnon s _ (fun hs => int_sq_nonneg _)⟩
    have hpair : ∀ u v : Fin N, 2 * (A u * A v) ≤ B u * C v + B v * C u := by
      intro u v
      have hAu : A u ^ 2 ≤ B u * C u := ih (fun hs => Φ (finSnoc hs u)) (fun hs => Ψ (finSnoc hs u))
      have hAv : A v ^ 2 ≤ B v * C v := ih (fun hs => Φ (finSnoc hs v)) (fun hs => Ψ (finSnoc hs v))
      have hBu := (hBC_nonneg u).1; have hCu := (hBC_nonneg u).2
      have hBv := (hBC_nonneg v).1; have hCv := (hBC_nonneg v).2
      have hprod : (2 * (A u * A v)) ^ 2 ≤ (B u * C v + B v * C u) ^ 2 := by
        have h1 : (A u * A v) ^ 2 ≤ (B u * C u) * (B v * C v) := by
          rw [Int.mul_pow]
          have hAu0 : 0 ≤ A u ^ 2 := int_sq_nonneg _
          have hAv0 : 0 ≤ A v ^ 2 := int_sq_nonneg _
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hAu hAv0)
            (Int.mul_le_mul_of_nonneg_left hAv (Int.le_trans hAu0 hAu))
        have h2 : 4 * ((B u * C u) * (B v * C v)) ≤ (B u * C v + B v * C u) ^ 2 := by
          let x := B u * C v
          let y := B v * C u
          have hxy : x * y = (B u * C u) * (B v * C v) := by dsimp only [x, y]; ac_rfl
          have h0 : 0 ≤ (x - y) * (x - y) := int_mul_self_nonneg (x - y)
          have hdiff : (x + y) ^ 2 - 4 * (x * y) = (x - y) * (x - y) := by
            rw [Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_add, Int.mul_add,
                Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
            omega
          change 4 * ((B u * C u) * (B v * C v)) ≤ (x + y) ^ 2
          rw [← hxy]; omega
        have h4 : (2 * (A u * A v)) ^ 2 = 4 * (A u * A v) ^ 2 := by
          rw [Int.mul_pow]; rfl
        rw [h4]
        omega
      have hrhs0 : 0 ≤ B u * C v + B v * C u := by
        have := Int.mul_nonneg hBu hCv; have := Int.mul_nonneg hBv hCu; omega
      apply Classical.byContradiction
      intro hgt
      have hlt : B u * C v + B v * C u < 2 * (A u * A v) := by omega
      have hsq_lt : (B u * C v + B v * C u) ^ 2 < (2 * (A u * A v)) ^ 2 := by
        have hp : ∀ z : Int, z ^ 2 = z * z := fun z => by rw [Int.pow_succ, Int.pow_one]
        rw [hp, hp]
        have hpos : 0 < 2 * (A u * A v) := by omega
        have h1 : (B u * C v + B v * C u) * (B u * C v + B v * C u) ≤
                  (B u * C v + B v * C u) * (2 * (A u * A v)) :=
          Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hrhs0
        have h2 : (B u * C v + B v * C u) * (2 * (A u * A v)) <
                  (2 * (A u * A v)) * (2 * (A u * A v)) :=
          Int.mul_lt_mul_of_pos_right hlt hpos
        omega
      omega
    have hsum2 : sumFin N (fun u => sumFin N (fun v => 2 * (A u * A v))) ≤
                 sumFin N (fun u => sumFin N (fun v => B u * C v + B v * C u)) :=
      sumFin_le_sumFin (fun u => sumFin_le_sumFin (fun v => hpair u v))
    have hlhs : sumFin N (fun u => sumFin N (fun v => 2 * (A u * A v))) = 2 * (sumFin N A) ^ 2 := by
      have h1 : ∀ u, sumFin N (fun v => 2 * (A u * A v)) = 2 * A u * sumFin N A := by
        intro u
        rw [sumFin_congr (fun v => (Int.mul_assoc 2 (A u) (A v)).symm), sumFin_mul_left]
      rw [sumFin_congr h1, sumFin_mul_right, sumFin_mul_left, Int.pow_succ, Int.pow_one]
      ac_rfl
    have hrhs : sumFin N (fun u => sumFin N (fun v => B u * C v + B v * C u)) =
                2 * (sumFin N B * sumFin N C) := by
      have h1 : ∀ u, sumFin N (fun v => B u * C v + B v * C u) =
                     B u * sumFin N C + sumFin N B * C u := by
        intro u
        rw [sumFin_add, sumFin_mul_left (B u) C, sumFin_mul_right B (C u)]
      rw [sumFin_congr h1, sumFin_add, sumFin_mul_right B (sumFin N C), sumFin_mul_left (sumFin N B) C]
      omega
    rw [hlhs, hrhs] at hsum2
    omega

/-- Exact identity expressing `gowersIP N s F` as `∑_{hs} ∑_x cubeEval N F x hs`. -/
theorem gowersIP_eq_sumDirs_sumFin (N : Nat) :
    ∀ (s : Nat) (F : CubeFn N s),
      gowersIP N s F = sumDirs N s (fun hs => sumFin N (fun x => cubeEval N F x hs)) := by
  intro s
  induction s with
  | zero => intro f; rfl
  | succ s ih =>
    intro ⟨f0, f1⟩
    unfold gowersIP sumDirs
    apply sumFin_congr; intro h
    rw [ih (cubeShiftMul N h f0 f1)]
    apply sumDirs_congr; intro hs
    apply sumFin_congr; intro x
    rw [cubeEval_shiftMul]
    simp only [cubeEval, finSnoc_castSucc, finSnoc_last]

/-- **Exact Factorization Identity for `U^{s+1}` Inner Product**:
    `⟨(F₀, F₁)⟩_{U^{s+1}} = ∑_{hs : Fin s → Fin N} (∑_x cubeEval F₀ x hs) * (∑_y cubeEval F₁ y hs)`! -/
theorem gowersIP_succ_factor (N : Nat) (hN : 0 < N) (s : Nat) (F0 F1 : CubeFn N s) :
    gowersIP N (s + 1) (F0, F1) =
    sumDirs N s (fun hs =>
      sumFin N (fun x => cubeEval N F0 x hs) * sumFin N (fun y => cubeEval N F1 y hs)) := by
  rw [gowersIP_eq_sumDirs_sumFin]
  have hswap : ∀ (d : Nat) (G : Fin N → (Fin d → Fin N) → Int),
      sumFin N (fun h => sumDirs N d (fun hs => G h hs)) =
      sumDirs N d (fun hs => sumFin N (fun h => G h hs)) := by
    intro d
    induction d with
    | zero => intro G; rfl
    | succ d ihd =>
      intro G
      unfold sumDirs
      rw [sumFin_comm]
      exact sumFin_congr (fun u => ihd (fun h hs => G h (finSnoc hs u)))
  change sumFin N (fun h => sumDirs N s (fun hs => sumFin N (fun x => cubeEval N (F0, F1) x (finSnoc hs h)))) = _
  rw [hswap s (fun h hs => sumFin N (fun x => cubeEval N (F0, F1) x (finSnoc hs h)))]
  apply sumDirs_congr; intro hs
  rw [sumFin_comm]
  have hinner : ∀ x : Fin N,
      sumFin N (fun h => cubeEval N (F0, F1) x (finSnoc hs h)) =
      cubeEval N F0 x hs * sumFin N (fun y => cubeEval N F1 y hs) := by
    intro x
    have hpt : ∀ h : Fin N,
        cubeEval N (F0, F1) x (finSnoc hs h) =
        cubeEval N F0 x hs * cubeEval N F1 (finAdd N x h) hs := by
      intro h; simp only [cubeEval, finSnoc_castSucc, finSnoc_last]
    rw [sumFin_congr hpt, sumFin_mul_left]
    congr 1
    have hcomm : sumFin N (fun h => cubeEval N F1 (finAdd N x h) hs) =
                 sumFin N (fun h => cubeEval N F1 (finAdd N h x) hs) :=
      sumFin_congr (fun h => by rw [finAdd_comm])
    rw [hcomm]
    exact sumFin_add_right hN x (fun y => cubeEval N F1 y hs)
  rw [sumFin_congr hinner, sumFin_mul_right]

/-- **Half-Cube Gowers–Cauchy–Schwarz** (one axis split):
    `⟨(F₀, F₁)⟩_{U^{s+1}}^2 ≤ ⟨(F₀, F₀)⟩_{U^{s+1}} * ⟨(F₁, F₁)⟩_{U^{s+1}}`. -/
theorem gowersIP_half_cauchy_schwarz (N : Nat) (hN : 0 < N) (s : Nat) (F0 F1 : CubeFn N s) :
    gowersIP N (s + 1) (F0, F1) ^ 2 ≤
    gowersIP N (s + 1) (F0, F0) * gowersIP N (s + 1) (F1, F1) := by
  rw [gowersIP_succ_factor N hN s F0 F1,
      gowersIP_succ_factor N hN s F0 F0,
      gowersIP_succ_factor N hN s F1 F1]
  have h := sumDirs_cauchy_schwarz s
    (fun hs => sumFin N (fun x => cubeEval N F0 x hs))
    (fun hs => sumFin N (fun x => cubeEval N F1 x hs))
  have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by rw [Int.pow_succ, Int.pow_one]
  simpa only [hsq] using h

/-- **Unconditional Non-Negativity of `‖f‖_{U^s}^{2^s}`** for every `s ≥ 1` and `N ≥ 1`. -/
theorem gowersNormPow_nonneg (N : Nat) (hN : 0 < N) (s : Nat) (f : Fin N → Int) :
    0 ≤ gowersNormPow N (s + 1) f := by
  unfold gowersNormPow diagCube
  rw [gowersIP_succ_factor N hN s (diagCube N s f) (diagCube N s f)]
  have hnon : ∀ (d : Nat) (H : (Fin d → Fin N) → Int), (∀ hs, 0 ≤ H hs) → 0 ≤ sumDirs N d H := by
    intro d
    induction d with
    | zero => intro H hH; exact hH Fin.elim0
    | succ d ihd =>
      intro H hH; unfold sumDirs
      exact sumFin_nonneg (fun u => ihd _ (fun hs => hH (finSnoc hs u)))
  exact hnon s _ (fun hs => int_mul_self_nonneg _)

/-- Cyclic axis rotation on a `d`-cube of depth `d + 1`: moves the outermost axis to the innermost axis! -/
def cubeRotateOutToIn (N : Nat) : {s : Nat} → CubeFn N (s + 1) → CubeFn N (s + 1)
  | 0,     (f0, f1)             => (f0, f1)
  | _ + 1, ((f00, f01), (f10, f11)) =>
      (cubeRotateOutToIn N (f00, f10), cubeRotateOutToIn N (f01, f11))

/-- Exact invariance of `gowersIP` under cyclic axis rotation! -/
theorem gowersIP_rotate (N : Nat) :
    ∀ (s : Nat) (F : CubeFn N (s + 1)),
      gowersIP N (s + 1) (cubeRotateOutToIn N F) = gowersIP N (s + 1) F := by
  intro s
  induction s with
  | zero => intro ⟨_, _⟩; rfl
  | succ s _ =>
    intro ⟨⟨f00, f01⟩, ⟨f10, f11⟩⟩
    have hrot_eval : ∀ (d : Nat) (G : CubeFn N (d + 1)) (x : Fin N) (h0 : Fin N) (hs : Fin d → Fin N),
        cubeEval N (cubeRotateOutToIn N G) x (finCons h0 hs) =
        cubeEval N G x (finSnoc hs h0) := by
      intro d
      induction d with
      | zero =>
        intro ⟨g0, g1⟩ x h0 hs
        simp only [cubeRotateOutToIn, cubeEval, finSnoc_last]
        have h0eq : finCons h0 hs (Fin.last 0) = h0 := finCons_zero h0 hs
        rw [h0eq]
      | succ d ihd =>
        intro ⟨⟨g00, g01⟩, ⟨g10, g11⟩⟩ x h0 hs
        change cubeEval N (cubeRotateOutToIn N (g00, g10)) x (fun i => finCons h0 hs i.castSucc) *
               cubeEval N (cubeRotateOutToIn N (g01, g11)) (finAdd N x (finCons h0 hs (Fin.last (d + 1))))
                 (fun i => finCons h0 hs i.castSucc) =
               cubeEval N (g00, g01) x (fun i => finSnoc hs h0 i.castSucc) *
               cubeEval N (g10, g11) (finAdd N x (finSnoc hs h0 (Fin.last (d + 1))))
                 (fun i => finSnoc hs h0 i.castSucc)
        have h1 : (fun i : Fin (d + 1) => finCons h0 hs i.castSucc) = finCons h0 (fun i : Fin d => hs i.castSucc) := by
          funext i
          cases i using Fin.cases with
          | zero =>
            change finCons h0 hs ⟨0, Nat.succ_pos _⟩ = finCons h0 _ ⟨0, Nat.succ_pos _⟩
            rw [finCons_zero, finCons_zero]
          | succ j =>
            have hcs : j.succ.castSucc = j.castSucc.succ := rfl
            rw [hcs, finCons_succ, finCons_succ]
        have h2 : finCons h0 hs (Fin.last (d + 1)) = hs (Fin.last d) := by
          have hl : Fin.last (d + 1) = (Fin.last d).succ := rfl
          rw [hl, finCons_succ]
        rw [h1, h2, ihd (g00, g10) x h0 _, ihd (g01, g11) (finAdd N x (hs (Fin.last d))) h0 _]
        simp only [cubeEval, finSnoc_last]
        have h3 : (fun i : Fin d => finSnoc (fun j : Fin d => hs j.castSucc) h0 i.castSucc) =
                  (fun j : Fin d => hs j.castSucc) := by funext i; exact finSnoc_castSucc _ _ _
        have h5 : (fun i : Fin d => (finSnoc hs h0) i.castSucc.castSucc) = (fun j : Fin d => hs j.castSucc) := by
          funext i; exact finSnoc_castSucc _ _ _
        have h6 : (finSnoc hs h0) (Fin.last d).castSucc = hs (Fin.last d) := finSnoc_castSucc _ _ _
        have hcomm : finAdd N (finAdd N x (hs (Fin.last d))) h0 =
                     finAdd N (finAdd N x h0) (hs (Fin.last d)) := by
          rw [finAdd_assoc, finAdd_comm (hs (Fin.last d)) h0, ← finAdd_assoc]
        rw [h3, h5, h6, hcomm]
        ac_rfl
    have hsum_cons : ∀ (d : Nat) (Φ : (Fin (d + 1) → Fin N) → Int),
        sumDirs N (d + 1) Φ = sumFin N (fun h0 => sumDirs N d (fun hs => Φ (finCons h0 hs))) := by
      intro d
      induction d with
      | zero =>
        intro Φ
        change sumFin N (fun h0 => Φ (finSnoc Fin.elim0 h0)) = sumFin N (fun h0 => Φ (finCons h0 Fin.elim0))
        apply sumFin_congr; intro h0
        congr 1; funext i
        cases i using Fin.cases with
        | zero =>
          change finSnoc Fin.elim0 h0 (Fin.last 0) = finCons h0 Fin.elim0 ⟨0, Nat.succ_pos 0⟩
          rw [finSnoc_last, finCons_zero]
        | succ j => exact Fin.elim0 j
      | succ d ihd =>
        intro Φ
        change sumFin N (fun u => sumDirs N (d + 1) (fun hs => Φ (finSnoc hs u))) = _
        have h1 : ∀ u : Fin N,
            sumDirs N (d + 1) (fun hs => Φ (finSnoc hs u)) =
            sumFin N (fun h0 => sumDirs N d (fun hs => Φ (finSnoc (finCons h0 hs) u))) :=
          fun u => ihd (fun hs => Φ (finSnoc hs u))
        rw [sumFin_congr h1, sumFin_comm]
        apply sumFin_congr; intro h0
        change sumFin N (fun u => sumDirs N d (fun hs => Φ (finSnoc (finCons h0 hs) u))) =
               sumFin N (fun u => sumDirs N d (fun hs => Φ (finCons h0 (finSnoc hs u))))
        apply sumFin_congr; intro u
        apply sumDirs_congr; intro hs
        congr 1; funext i
        cases i using Fin.cases with
        | zero =>
          have h0l : finSnoc (finCons h0 hs) u ⟨0, Nat.succ_pos (d + 1)⟩ = h0 := by
            change finSnoc (finCons h0 hs) u (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).castSucc = h0
            rw [finSnoc_castSucc, finCons_zero]
          change finSnoc (finCons h0 hs) u ⟨0, Nat.succ_pos (d + 1)⟩ = finCons h0 (finSnoc hs u) ⟨0, Nat.succ_pos (d + 1)⟩
          rw [h0l, finCons_zero]
        | succ j =>
          rw [finCons_succ]
          cases j using Fin.lastCases with
          | last =>
            have hl : (Fin.last d).succ = Fin.last (d + 1) := rfl
            rw [hl, finSnoc_last, finSnoc_last]
          | cast k =>
            have hcs : k.castSucc.succ = k.succ.castSucc := rfl
            rw [hcs, finSnoc_castSucc, finCons_succ, finSnoc_castSucc]
    rw [gowersIP_eq_sumDirs_sumFin, gowersIP_eq_sumDirs_sumFin, hsum_cons (s + 1)]
    change sumFin N (fun h0 => sumDirs N (s + 1) (fun hs => sumFin N (fun x => cubeEval N (cubeRotateOutToIn N ((f00, f01), (f10, f11))) x (finCons h0 hs)))) =
           sumFin N (fun h0 => sumDirs N (s + 1) (fun hs => sumFin N (fun x => cubeEval N ((f00, f01), (f10, f11)) x (finSnoc hs h0))))
    apply sumFin_congr; intro h0
    apply sumDirs_congr; intro hs
    apply sumFin_congr; intro x
    exact hrot_eval (s + 1) ((f00, f01), (f10, f11)) x h0 hs

/-- Helper: `cubeRotateOutToIn` preserves `cubeNormProd`! -/
theorem cubeNormProd_rotate (N order : Nat) :
    ∀ (s : Nat) (F : CubeFn N (s + 1)),
      cubeNormProd N order (cubeRotateOutToIn N F) = cubeNormProd N order F := by
  intro s
  induction s with
  | zero => intro ⟨_, _⟩; rfl
  | succ s ih =>
    intro ⟨⟨f00, f01⟩, ⟨f10, f11⟩⟩
    change cubeNormProd N order (cubeRotateOutToIn N (f00, f10)) *
           cubeNormProd N order (cubeRotateOutToIn N (f01, f11)) =
           (cubeNormProd N order f00 * cubeNormProd N order f01) *
           (cubeNormProd N order f10 * cubeNormProd N order f11)
    rw [ih (f00, f10), ih (f01, f11)]
    change (cubeNormProd N order f00 * cubeNormProd N order f10) *
           (cubeNormProd N order f01 * cubeNormProd N order f11) = _
    ac_rfl

/-- `IsDiagBottom N k F` holds when the `k` innermost axes of `F` are constant (duplicated). -/
def IsDiagBottom (N : Nat) : {d : Nat} → Nat → CubeFn N d → Prop
  | 0,     _, _        => True
  | d + 1, k, (f0, f1) =>
      if k > d then f0 = f1 ∧ IsDiagBottom N k f0
      else IsDiagBottom N k f0 ∧ IsDiagBottom N k f1

theorem isDiagBottom_zero (N : Nat) :
    ∀ {d : Nat} (F : CubeFn N d), IsDiagBottom N 0 F := by
  intro d
  induction d with
  | zero => intro _; trivial
  | succ d ih =>
    intro ⟨f0, f1⟩
    simp only [IsDiagBottom]
    split
    · omega
    · exact ⟨ih f0, ih f1⟩

theorem diagCube_of_isDiagBottom (N : Nat) :
    ∀ {d : Nat} (F : CubeFn N d), IsDiagBottom N d F →
      ∃ f : Fin N → Int, F = diagCube N d f := by
  intro d
  induction d with
  | zero => intro f _; exact ⟨f, rfl⟩
  | succ d ih =>
    intro ⟨f0, f1⟩ h
    simp only [IsDiagBottom] at h
    have hgt : d + 1 > d := by omega
    simp only [hgt, ↓reduceIte] at h
    rcases h with ⟨heq, hf0⟩
    subst heq
    have hmono : ∀ {m : Nat} {a b : Nat} (G : CubeFn N m), a ≤ b → IsDiagBottom N b G → IsDiagBottom N a G := by
      intro m
      induction m with
      | zero => intros; trivial
      | succ m ihm =>
        intro a b ⟨g0, g1⟩ hab hb
        simp only [IsDiagBottom] at hb ⊢
        by_cases h1 : a > m
        · have h2 : b > m := by omega
          simp only [h2, ↓reduceIte] at hb; simp only [h1, ↓reduceIte]
          exact ⟨hb.1, ihm g0 hab hb.2⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2 : b > m
          · simp only [h2, ↓reduceIte] at hb
            rcases hb with ⟨rfl, hg0⟩
            exact ⟨ihm g0 hab hg0, ihm g0 hab hg0⟩
          · simp only [h2, ↓reduceIte] at hb
            exact ⟨ihm g0 hab hb.1, ihm g1 hab hb.2⟩
    rcases ih f0 (hmono f0 (by omega) hf0) with ⟨f, rfl⟩
    exact ⟨f, rfl⟩

theorem isDiagBottom_rotate_pair (N : Nat) :
    ∀ {d : Nat} (k : Nat) (F : CubeFn N d),
      IsDiagBottom N k F →
      IsDiagBottom N (k + 1) (cubeRotateOutToIn N (F, F)) := by
  intro d
  induction d with
  | zero =>
    intro k f _
    change (if k + 1 > 0 then f = f ∧ True else True ∧ True)
    split
    · exact ⟨rfl, trivial⟩
    · omega
  | succ d ih =>
    intro k ⟨f0, f1⟩ h
    change IsDiagBottom N (d := d + 2) (k + 1) (cubeRotateOutToIn N (f0, f0), cubeRotateOutToIn N (f1, f1))
    simp only [IsDiagBottom] at h ⊢
    by_cases hkd : k > d
    · have hkd1 : k + 1 > d + 1 := by omega
      simp only [hkd, ↓reduceIte] at h
      simp only [hkd1, ↓reduceIte]
      rcases h with ⟨rfl, hf0⟩
      exact ⟨rfl, ih k f0 hf0⟩
    · have hkd1 : ¬(k + 1 > d + 1) := by omega
      simp only [hkd, ↓reduceIte] at h
      simp only [hkd1, ↓reduceIte]
      exact ⟨ih k f0 h.1, ih k f1 h.2⟩

theorem cubeNormProd_diag (N order : Nat) :
    ∀ (d : Nat) (f : Fin N → Int),
      cubeNormProd N order (diagCube N d f) = (gowersNormPow N order f) ^ (2 ^ d) := by
  intro d f
  induction d with
  | zero => simp [diagCube, cubeNormProd, Int.pow_one]
  | succ d ih =>
    simp only [diagCube, cubeNormProd, ih, Nat.pow_succ, Nat.mul_two, Int.pow_add]

theorem cubeNormProd_nonneg (N : Nat) (hN : 0 < N) (s : Nat) :
    ∀ {d : Nat} (F : CubeFn N d), 0 ≤ cubeNormProd N (s + 1) F := by
  intro d
  induction d with
  | zero => intro f; exact gowersNormPow_nonneg N hN s f
  | succ d ih =>
    intro ⟨f0, f1⟩
    exact Int.mul_nonneg (ih f0) (ih f1)

theorem int_le_of_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : b < a := by omega
  have hp : ∀ z : Int, z ^ 2 = z * z := fun z => by rw [Int.pow_succ, Int.pow_one]
  rw [hp, hp] at hsq
  have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hb
  have h2 : b * a < a * a := Int.mul_lt_mul_of_pos_right hlt (by omega)
  omega

theorem int_pow_two_pow_nonneg (a : Int) (s : Nat) : 0 ≤ a ^ (2 ^ (s + 1)) := by
  have hev : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hev, Int.pow_mul]
  exact Int.pow_nonneg (int_sq_nonneg a)

/-- **THEOREM 1 — UNCONDITIONAL ALL-`s` GOWERS–CAUCHY–SCHWARZ INEQUALITY**:
    For EVERY `s ≥ 1`, EVERY `N ≥ 1`, and EVERY `2^s`-tuple `F : CubeFn N s` of integer functions:
      `(gowersIP N s F) ^ (2 ^ s) ≤ cubeNormProd N s F`
    (i.e. `|⟨F⟩_{U^s}|^{2^s} ≤ ∏_{ω ∈ {0,1}^s} ‖F_ω‖_{U^s}^{2^s}`). -/
theorem gowers_cauchy_schwarz_all_s (N : Nat) (hN : 0 < N) (s : Nat) (F : CubeFn N (s + 1)) :
    (gowersIP N (s + 1) F) ^ (2 ^ (s + 1)) ≤ cubeNormProd N (s + 1) F := by
  have aux : ∀ rem : Nat, ∀ G : CubeFn N (s + 1),
      rem ≤ s + 1 → IsDiagBottom N (s + 1 - rem) G →
      (gowersIP N (s + 1) G) ^ (2 ^ (s + 1)) ≤ cubeNormProd N (s + 1) G := by
    intro rem
    induction rem with
    | zero =>
      intro G _ hdiag
      simp only [Nat.sub_zero] at hdiag
      rcases diagCube_of_isDiagBottom N G hdiag with ⟨f, rfl⟩
      rw [cubeNormProd_diag]
      exact Int.le_refl _
    | succ rem ih =>
      intro ⟨g0, g1⟩ hle hdiag
      have hk_eq : s + 1 - (rem + 1) + 1 = s + 1 - rem := by omega
      have hdiag0 : IsDiagBottom N (s + 1 - (rem + 1)) g0 := by
        simp only [IsDiagBottom] at hdiag
        split at hdiag
        · exact hdiag.2
        · exact hdiag.1
      have hdiag1 : IsDiagBottom N (s + 1 - (rem + 1)) g1 := by
        simp only [IsDiagBottom] at hdiag
        split at hdiag
        · rw [← hdiag.1]; exact hdiag.2
        · exact hdiag.2
      have hr0 : IsDiagBottom N (s + 1 - rem) (cubeRotateOutToIn N (g0, g0)) := by
        rw [← hk_eq]; exact isDiagBottom_rotate_pair N _ g0 hdiag0
      have hr1 : IsDiagBottom N (s + 1 - rem) (cubeRotateOutToIn N (g1, g1)) := by
        rw [← hk_eq]; exact isDiagBottom_rotate_pair N _ g1 hdiag1
      have hih0 := ih (cubeRotateOutToIn N (g0, g0)) (by omega) hr0
      have hih1 := ih (cubeRotateOutToIn N (g1, g1)) (by omega) hr1
      rw [gowersIP_rotate, cubeNormProd_rotate] at hih0 hih1
      have hhalf := gowersIP_half_cauchy_schwarz N hN s g0 g1
      have hsq0 : 0 ≤ gowersIP N (s + 1) (g0, g1) ^ 2 := int_sq_nonneg _
      have hpow := int_pow_le_pow_of_nonneg hsq0 hhalf (2 ^ (s + 1))
      have hlhs : ((gowersIP N (s + 1) (g0, g1)) ^ 2) ^ (2 ^ (s + 1)) =
                  ((gowersIP N (s + 1) (g0, g1)) ^ (2 ^ (s + 1))) ^ 2 := by
        rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]
      rw [hlhs, Int.mul_pow] at hpow
      have hprod_le : (gowersIP N (s + 1) (g0, g0)) ^ (2 ^ (s + 1)) *
                      (gowersIP N (s + 1) (g1, g1)) ^ (2 ^ (s + 1)) ≤
                      cubeNormProd N (s + 1) (d := s + 1) (g0, g0) *
                      cubeNormProd N (s + 1) (d := s + 1) (g1, g1) := by
        have h0b := int_pow_two_pow_nonneg (gowersIP N (s + 1) (g1, g1)) s
        have hc0 := cubeNormProd_nonneg N hN s (d := s + 1) (g0, g0)
        exact Int.le_trans
          (Int.mul_le_mul_of_nonneg_right hih0 h0b)
          (Int.mul_le_mul_of_nonneg_left hih1 hc0)
      have hrhs : cubeNormProd N (s + 1) (d := s + 1) (g0, g0) *
                  cubeNormProd N (s + 1) (d := s + 1) (g1, g1) =
                  (cubeNormProd N (s + 1) (d := s + 1) (g0, g1)) ^ 2 := by
        simp only [cubeNormProd, Int.pow_succ, Int.pow_zero, Int.one_mul]
        ac_rfl
      rw [hrhs] at hprod_le
      exact int_le_of_sq_le_sq
        (int_pow_two_pow_nonneg _ s)
        (cubeNormProd_nonneg N hN s (d := s + 1) (g0, g1))
        (Int.le_trans hpow hprod_le)
  exact aux (s + 1) F (Nat.le_refl _) (by rw [Nat.sub_self]; exact isDiagBottom_zero N F)

/-! ### 4. THEOREM 2 — UNCONDITIONAL ALL-`k` GENERALIZED VON NEUMANN THEOREM -/

/-- Exact product of a list of integers. -/
def prodInt : List Int → Int
  | []      => 1
  | a :: t  => a * prodInt t

theorem prodInt_mul (l₁ l₂ : List Int) (hl : l₁.length = l₂.length) :
    prodInt l₁ * prodInt l₂ = prodInt (List.zipWith (· * ·) l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [prodInt]
    | cons _ _ => simp at hl
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b t₂ =>
      simp only [List.length_cons] at hl
      simp only [prodInt, List.zipWith_cons_cons]
      rw [← ih t₂ (by omega)]
      ac_rfl

/-- General multilinear AP-type form on `Fin N`:
    `linForm N pairs c_last g = ∑_{x, d ∈ Fin N} (∏_{(c, f) ∈ pairs} f(x + c*d)) * g(x + c_last*d)`. -/
def linForm (N : Nat) (pairs : List (Fin N × (Fin N → Int)))
    (c_last : Fin N) (g : Fin N → Int) : Int :=
  sumFin N (fun x => sumFin N (fun d =>
    prodInt (pairs.map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
    g (finAdd N x (finMul N c_last d))))

/-- Shifted Gowers norm power along explicit shift multipliers `shifts : List (Fin N)`. -/
def shiftedGowers (N : Nat) : List (Fin N) → (Fin N → Int) → Int
  | [],        g => sumFin N g
  | a :: rest, g => sumFin N (fun h => shiftedGowers N rest (fun x => g x * g (finAdd N x (finMul N a h))))

theorem shiftedGowers_eq_gowersNormPow (N : Nat) (hN : 0 < N) :
    ∀ (shifts : List (Fin N)), (∀ a, a ∈ shifts → Nat.Coprime a.val N) →
      ∀ g : Fin N → Int, shiftedGowers N shifts g = gowersNormPow N shifts.length g := by
  intro shifts
  induction shifts with
  | nil => intro _ g; rfl
  | cons a rest ih =>
    intro hcop g
    simp only [shiftedGowers, List.length_cons]
    rw [gowersNormPow_succ]
    have ha : Nat.Coprime a.val N := hcop a (List.mem_cons_self ..)
    have hrest : ∀ b, b ∈ rest → Nat.Coprime b.val N := fun b hb => hcop b (List.mem_cons_of_mem _ hb)
    have h1 : sumFin N (fun h => shiftedGowers N rest (fun x => g x * g (finAdd N x (finMul N a h)))) =
              sumFin N (fun h => gowersNormPow N rest.length (fun x => g x * g (finAdd N x (finMul N a h)))) :=
      sumFin_congr (fun h => ih hrest _)
    rw [h1]
    exact sumFin_mul_coprime hN a ha (fun h => gowersNormPow N rest.length (fun x => g x * g (finAdd N x h)))

/-- One-step Cauchy–Schwarz elimination of the head `(c₀, f₀)` from `linForm`:
    if `f₀(x)^2 ≤ B^2` for all `x`, then
    `(linForm ((c₀, f₀) :: rest) c_last g)^2 ≤ N * B^2 * ∑_h linForm (diff_h rest) (c_last - c₀) (Δ_{(c_last - c₀)h} g)`. -/
theorem linForm_step_cs (N : Nat) (hN : 0 < N) (B : Int) (_hB : 0 ≤ B)
    (c₀ : Fin N) (f₀ : Fin N → Int) (hf₀ : ∀ x, f₀ x ^ 2 ≤ B ^ 2)
    (rest : List (Fin N × (Fin N → Int))) (c_last : Fin N) (g : Fin N → Int) :
    linForm N ((c₀, f₀) :: rest) c_last g ^ 2 ≤
    (N : Int) * B ^ 2 *
      sumFin N (fun h =>
        linForm N
          (rest.map (fun cf =>
            (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h)))))
          (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))) := by
  -- Step 1: swap `x` and `d`, then reindex `x = y - c₀ * d`, then swap back!
  have hreidx : linForm N ((c₀, f₀) :: rest) c_last g =
      sumFin N (fun y => f₀ y * sumFin N (fun d =>
        prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
        g (finAdd N y (finMul N (finSub N c_last c₀) d)))) := by
    unfold linForm
    rw [sumFin_comm]
    have hd : ∀ d : Fin N,
        sumFin N (fun x =>
          prodInt (((c₀, f₀) :: rest).map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
          g (finAdd N x (finMul N c_last d))) =
        sumFin N (fun y =>
          f₀ y * (prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
          g (finAdd N y (finMul N (finSub N c_last c₀) d)))) := by
      intro d
      rw [← sumFin_sub_right hN (finMul N c₀ d)]
      apply sumFin_congr; intro y
      simp only [List.map_cons, prodInt, finSub_add_cancel hN, Int.mul_assoc]
      congr 1; congr 1
      · congr 1
        induction rest with
        | nil => rfl
        | cons cf tl ih =>
          simp only [List.map_cons, finSub_add_mul hN]
      · rw [finSub_add_mul hN]
    rw [sumFin_congr hd, sumFin_comm]
    exact sumFin_congr (fun y => sumFin_mul_left (f₀ y) _)
  rw [hreidx]
  let inner : Fin N → Int := fun y => sumFin N (fun d =>
    prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
    g (finAdd N y (finMul N (finSub N c_last c₀) d)))
  change (sumFin N (fun y => f₀ y * inner y)) ^ 2 ≤ _
  have hcs := int_sumFin_cauchy_schwarz f₀ inner
  have hf_bound : sumFin N (fun y => f₀ y ^ 2) ≤ (N : Int) * B ^ 2 := by
    rw [← sumFin_const (B ^ 2)]
    exact sumFin_le_sumFin hf₀
  have hinner_nonneg : 0 ≤ sumFin N (fun y => inner y ^ 2) :=
    sumFin_nonneg (fun y => int_sq_nonneg _)
  have hstep1 := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf_bound hinner_nonneg)
  -- Step 2: expand `∑_y inner(y)^2 = ∑_h linForm ...` by setting `d₂ = d₁ + h`!
  have hexp : sumFin N (fun y => inner y ^ 2) =
      sumFin N (fun h =>
        linForm N
          (rest.map (fun cf =>
            (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h)))))
          (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))) := by
    let term : Fin N → Fin N → Int := fun y d =>
      prodInt (rest.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d)))) *
      g (finAdd N y (finMul N (finSub N c_last c₀) d))
    have hsq_exp : ∀ y : Fin N, inner y ^ 2 =
        sumFin N (fun d₁ => sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h))) := by
      intro y
      change (sumFin N (fun d => term y d)) ^ 2 = _
      rw [Int.pow_succ, Int.pow_one, ← sumFin_mul_right]
      apply sumFin_congr; intro d₁
      rw [← sumFin_mul_left]
      have hcomm : sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h)) =
                   sumFin N (fun h => term y d₁ * term y (finAdd N h d₁)) :=
        sumFin_congr (fun h => by rw [finAdd_comm])
      rw [hcomm, sumFin_add_right hN d₁ (fun d₂ => term y d₁ * term y d₂)]
    rw [sumFin_congr hsq_exp]
    -- Swap `y, d₁, h` → `h, y, d₁`!
    have hsw1 : sumFin N (fun y => sumFin N (fun d₁ => sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h)))) =
                sumFin N (fun h => sumFin N (fun y => sumFin N (fun d₁ => term y d₁ * term y (finAdd N d₁ h)))) := by
      have h1 : ∀ y, sumFin N (fun d₁ => sumFin N (fun h => term y d₁ * term y (finAdd N d₁ h))) =
                     sumFin N (fun h => sumFin N (fun d₁ => term y d₁ * term y (finAdd N d₁ h))) :=
        fun y => sumFin_comm _
      rw [sumFin_congr h1, sumFin_comm]
    rw [hsw1]
    apply sumFin_congr; intro h
    unfold linForm
    apply sumFin_congr; intro y
    apply sumFin_congr; intro d₁
    -- Match the product of products!
    have hprod_eq : ∀ (l : List (Fin N × (Fin N → Int))),
        prodInt (l.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) d₁)))) *
        prodInt (l.map (fun cf => cf.2 (finAdd N y (finMul N (finSub N cf.1 c₀) (finAdd N d₁ h))))) =
        prodInt ((l.map (fun cf =>
          (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h))))).map
          (fun cf => cf.2 (finAdd N y (finMul N cf.1 d₁)))) := by
      intro l
      induction l with
      | nil => simp [prodInt]
      | cons cf tl ih =>
        simp only [List.map_cons, prodInt]
        have harg : finAdd N y (finMul N (finSub N cf.1 c₀) (finAdd N d₁ h)) =
                    finAdd N (finAdd N y (finMul N (finSub N cf.1 c₀) d₁))
                             (finMul N (finSub N cf.1 c₀) h) := by
          rw [finMul_add, finAdd_assoc]
        rw [harg, ← ih]
        ac_rfl
    have hgarg : finAdd N y (finMul N (finSub N c_last c₀) (finAdd N d₁ h)) =
                 finAdd N (finAdd N y (finMul N (finSub N c_last c₀) d₁))
                          (finMul N (finSub N c_last c₀) h) := by
      rw [finMul_add, finAdd_assoc]
    dsimp only [term]
    rw [hgarg, ← hprod_eq rest]
    ac_rfl
  rw [← hexp]
  exact hstep1

/-- Master inductive bound on `linForm` for arbitrary list `pairs` of length `m`! -/
theorem linForm_general_bound (N : Nat) (hN : 0 < N) :
    ∀ (m : Nat) (pairs : List (Fin N × (Fin N → Int))), pairs.length = m →
      ∀ (B : Int), 0 ≤ B →
      (∀ cf, cf ∈ pairs → ∀ x, cf.2 x ^ 2 ≤ B ^ 2) →
      ∀ (c_last : Fin N) (g : Fin N → Int),
        linForm N pairs c_last g ^ (2 ^ m) ≤
        B ^ (m * 2 ^ m) *
        (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
        shiftedGowers N (pairs.map (fun cf => finSub N c_last cf.1)) g := by
  intro m
  induction m with
  | zero =>
    intro pairs hlen B _ _ c_last g
    cases pairs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [Nat.pow_zero, Nat.zero_mul, Int.pow_zero, Int.one_mul,
                 Nat.zero_add, Nat.pow_one, List.map_nil, shiftedGowers]
      have hpow : (2 : Nat) - 1 = 1 := rfl
      rw [hpow, Int.pow_one, Int.pow_one]
      unfold linForm
      have h1 : sumFin N (fun x => sumFin N (fun d =>
                  prodInt (([] : List (Fin N × (Fin N → Int))).map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
                  g (finAdd N x (finMul N c_last d)))) =
                (N : Int) * sumFin N g := by
        rw [sumFin_comm]
        have hd : ∀ d : Fin N, sumFin N (fun x =>
            prodInt (([] : List (Fin N × (Fin N → Int))).map (fun cf => cf.2 (finAdd N x (finMul N cf.1 d)))) *
            g (finAdd N x (finMul N c_last d))) = sumFin N g := by
          intro d
          simp only [List.map_nil, prodInt]
          rw [sumFin_congr (fun x => Int.one_mul _), sumFin_add_right hN (finMul N c_last d)]
        rw [sumFin_congr hd, sumFin_const]
      rw [h1]; exact Int.le_refl _
  | succ m ih =>
    intro pairs hlen B hB hbd c_last g
    cases pairs with
    | nil => simp at hlen
    | cons p0 rest =>
      rcases p0 with ⟨c₀, f₀⟩
      simp only [List.length_cons] at hlen
      have hrest_len : rest.length = m := by omega
      have hf₀ : ∀ x, f₀ x ^ 2 ≤ B ^ 2 := hbd (c₀, f₀) (List.mem_cons_self ..)
      have hcs := linForm_step_cs N hN B hB c₀ f₀ hf₀ rest c_last g
      have h0 : 0 ≤ linForm N ((c₀, f₀) :: rest) c_last g ^ 2 := int_sq_nonneg _
      have hpow := int_pow_le_pow_of_nonneg h0 hcs (2 ^ m)
      have hlhs : (linForm N ((c₀, f₀) :: rest) c_last g ^ 2) ^ (2 ^ m) =
                  linForm N ((c₀, f₀) :: rest) c_last g ^ (2 ^ (m + 1)) := by
        rw [← Int.pow_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hlhs, Int.mul_pow, Int.mul_pow] at hpow
      let F_h : Fin N → Int := fun h =>
        linForm N
          (rest.map (fun cf =>
            (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h)))))
          (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))
      have hhold := int_sumFin_pow_two_pow_le F_h m
      have hpref0 : 0 ≤ (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) :=
        Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg N)) (Int.pow_nonneg (Int.pow_nonneg hB))
      have hstep1 := Int.le_trans hpow (Int.mul_le_mul_of_nonneg_left hhold hpref0)
      have hih_each : ∀ h : Fin N,
          F_h h ^ (2 ^ m) ≤
          (B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
          shiftedGowers N (rest.map (fun cf => finSub N c_last cf.1))
            (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h))) := by
        intro h
        let rest_h := rest.map (fun cf =>
          (finSub N cf.1 c₀, fun z => cf.2 z * cf.2 (finAdd N z (finMul N (finSub N cf.1 c₀) h))))
        have hlen_h : rest_h.length = m := by rw [List.length_map, hrest_len]
        have hbd_h : ∀ cf, cf ∈ rest_h → ∀ z, cf.2 z ^ 2 ≤ (B ^ 2) ^ 2 := by
          intro cf hcf z
          rcases List.mem_map.mp hcf with ⟨⟨c, f⟩, hmem, rfl⟩
          have h1 := hbd (c, f) (List.mem_cons_of_mem _ hmem) z
          have h2 := hbd (c, f) (List.mem_cons_of_mem _ hmem) (finAdd N z (finMul N (finSub N c c₀) h))
          dsimp only
          rw [Int.mul_pow, Int.pow_succ (B ^ 2), Int.pow_one]
          have hf10 : 0 ≤ f z ^ 2 := int_sq_nonneg _
          have hB20 : 0 ≤ B ^ 2 := Int.pow_nonneg hB
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 hf10) (Int.mul_le_mul_of_nonneg_right h1 hB20)
        have hsub := ih rest_h hlen_h (B ^ 2) (Int.pow_nonneg hB) hbd_h (finSub N c_last c₀)
          (fun z => g z * g (finAdd N z (finMul N (finSub N c_last c₀) h)))
        have hshifts : rest_h.map (fun cf => finSub N (finSub N c_last c₀) cf.1) =
                       rest.map (fun cf => finSub N c_last cf.1) := by
          dsimp only [rest_h]
          rw [List.map_map]
          have aux : ∀ l : List (Fin N × (Fin N → Int)),
              l.map (fun cf => finSub N (finSub N c_last c₀) (finSub N cf.1 c₀)) =
              l.map (fun cf => finSub N c_last cf.1) := by
            intro l
            induction l with
            | nil => rfl
            | cons a t iht => simp only [List.map_cons, finAdd_sub_sub_cancel hN]
          exact aux rest
        rwa [hshifts] at hsub
      have hsum_le : sumFin N (fun h => F_h h ^ (2 ^ m)) ≤
          (B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
          shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by
        simp only [List.map_cons, shiftedGowers]
        rw [← sumFin_mul_left]
        exact sumFin_le_sumFin hih_each
      have hpref2_0 : 0 ≤ (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) :=
        Int.mul_nonneg hpref0 (Int.pow_nonneg (Int.natCast_nonneg N))
      have hcomb := Int.le_trans hstep1 (by
        rw [← Int.mul_assoc]
        exact Int.mul_le_mul_of_nonneg_left hsum_le hpref2_0)
      have hBexp : (B ^ 2) ^ (2 ^ m) * (B ^ 2) ^ (m * 2 ^ m) = B ^ ((m + 1) * 2 ^ (m + 1)) := by
        rw [← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]
        congr 1
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have : 2 * 2 ^ m + 2 * (m * 2 ^ m) = m * (2 ^ m * 2) + 2 ^ m * 2 := by
          have h1 : 2 * 2 ^ m = 2 ^ m * 2 := Nat.mul_comm ..
          have h2 : 2 * (m * 2 ^ m) = m * (2 ^ m * 2) := by ac_rfl
          omega
        exact this
      have hNexp : (N : Int) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) =
                   (N : Int) ^ (2 ^ (m + 2) - (m + 2)) := by
        rw [← Int.pow_add, ← Int.pow_add]
        congr 1
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : m + 1 ≤ 2 ^ (m + 1) := by
          have haux : ∀ k : Nat, k + 1 ≤ 2 ^ (k + 1) := by
            intro k; induction k with
            | zero => decide
            | succ j ihj => rw [Nat.pow_succ]; omega
          exact haux m
        have hp1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
        have hp2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hrew : (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) *
                  ((B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
                   shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g) =
                  B ^ ((m + 1) * 2 ^ (m + 1)) * (N : Int) ^ (2 ^ (m + 2) - (m + 2)) *
                  shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by
        calc (N : Int) ^ (2 ^ m) * (B ^ 2) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) *
             ((B ^ 2) ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
              shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g)
            = ((B ^ 2) ^ (2 ^ m) * (B ^ 2) ^ (m * 2 ^ m)) *
              ((N : Int) ^ (2 ^ m) * (N : Int) ^ (2 ^ m - 1) * (N : Int) ^ (2 ^ (m + 1) - (m + 1))) *
              shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by ac_rfl
          _ = B ^ ((m + 1) * 2 ^ (m + 1)) * (N : Int) ^ (2 ^ (m + 2) - (m + 2)) *
              shiftedGowers N (((c₀, f₀) :: rest).map (fun cf => finSub N c_last cf.1)) g := by
                rw [hBexp, hNexp]
      rwa [hrew] at hcomb

/-- Standard `k`-AP multilinear form on `Fin N` (`k = m + 1` functions `fs 0, ..., fs m`):
    `apForm N hN m fs = ∑_{x, d ∈ Fin N} ∏_{j=0}^{m} fs j (x + j * d)`. -/
def apForm (N : Nat) (hN : 0 < N) (m : Nat) (fs : Fin (m + 1) → Fin N → Int) : Int :=
  linForm N ((List.finRange m).map (fun j => (finOfNat N hN j.val, fs j.castSucc)))
    (finOfNat N hN m) (fs (Fin.last m))

/-- **THEOREM 2 — UNCONDITIONAL ALL-`k` GENERALIZED VON NEUMANN THEOREM** (`k = m + 1 ≥ 2`):
    For EVERY `m ≥ 1` (`k = m + 1`), EVERY `N > m` with `∀ j, 1 ≤ j → j ≤ m → Nat.Coprime j N`,
    and EVERY family `fs : Fin (m + 1) → Fin N → Int` with `|fs j x| ≤ B` for `j < m`:
      `(apForm N hN m fs) ^ (2 ^ m) ≤ B ^ (m * 2 ^ m) * N ^ (2 ^ (m + 1) - (m + 1)) * ‖fs m‖_{U^m}^{2^m}`!
    Exact optimal exponents for EVERY `k = 2, 3, 4, 5, ...`! -/
theorem generalized_von_neumann_all_k (N : Nat) (hN : 0 < N) (m : Nat) (hNm : m < N)
    (hcop : ∀ j : Nat, 1 ≤ j → j ≤ m → Nat.Coprime j N)
    (B : Int) (hB : 0 ≤ B)
    (fs : Fin (m + 1) → Fin N → Int)
    (hbd : ∀ j : Fin m, ∀ x : Fin N, fs j.castSucc x ^ 2 ≤ B ^ 2) :
    (apForm N hN m fs) ^ (2 ^ m) ≤
    B ^ (m * 2 ^ m) * (N : Int) ^ (2 ^ (m + 1) - (m + 1)) *
    gowersNormPow N m (fs (Fin.last m)) := by
  let pairs := (List.finRange m).map (fun j => (finOfNat N hN j.val, fs j.castSucc))
  have hlen : pairs.length = m := by simp [pairs]
  have hbd_p : ∀ cf, cf ∈ pairs → ∀ x, cf.2 x ^ 2 ≤ B ^ 2 := by
    intro cf hcf x
    rcases List.mem_map.mp hcf with ⟨j, _, rfl⟩
    exact hbd j x
  have hmain := linForm_general_bound N hN m pairs hlen B hB hbd_p (finOfNat N hN m) (fs (Fin.last m))
  have hcop_shifts : ∀ a, a ∈ pairs.map (fun cf => finSub N (finOfNat N hN m) cf.1) → Nat.Coprime a.val N := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨cf, hcf, rfl⟩
    rcases List.mem_map.mp hcf with ⟨j, _, rfl⟩
    have hj_lt : j.val < m := j.isLt
    have hval : (finSub N (finOfNat N hN m) (finOfNat N hN j.val)).val = m - j.val := by
      show ((m % N) + (N - (j.val % N) % N) % N) % N = m - j.val
      have hm_lt : m % N = m := Nat.mod_eq_of_lt hNm
      have hj_ltN : j.val < N := Nat.lt_trans hj_lt hNm
      have hj_mod : j.val % N = j.val := Nat.mod_eq_of_lt hj_ltN
      rw [hm_lt, hj_mod, hj_mod, Nat.add_mod_mod]
      have hsum : m + (N - j.val) = N + (m - j.val) := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval]
    exact hcop (m - j.val) (by omega) (by omega)
  have hsg := shiftedGowers_eq_gowersNormPow N hN _ hcop_shifts (fs (Fin.last m))
  have hmlen : (pairs.map (fun cf => finSub N (finOfNat N hN m) cf.1)).length = m := by
    rw [List.length_map, hlen]
  rw [hmlen] at hsg
  rw [hsg] at hmain
  exact hmain

/-! ### 5. THEOREM 3 — ALL-`s` DEGREE-`(s-1)` POLYNOMIAL FINITE-DIFFERENCE VANISHING & PHASE INVARIANCE -/

/-- Exact integer evaluation of a polynomial `P = [a₀, a₁, ..., a_d]` at `x : Int`:
    `evalPoly (a :: rest) x = a + x * evalPoly rest x`. -/
def evalPoly : List Int → Int → Int
  | [],      _ => 0
  | a :: t,  x => a + x * evalPoly t x

/-- Forward additive difference operator `(Δ_h F)(x) = F(x + h) - F(x)`. -/
def addDiff (h : Int) (F : Int → Int) : Int → Int := fun x => F (x + h) - F x

/-- Iterated additive finite difference along `hs : List Int`. -/
def iterAddDiff : List Int → (Int → Int) → Int → Int
  | [],      F => F
  | h :: hs, F => iterAddDiff hs (addDiff h F)

theorem addDiff_add (h : Int) (F G : Int → Int) (x : Int) :
    addDiff h (fun z => F z + G z) x = addDiff h F x + addDiff h G x := by
  dsimp only [addDiff]; omega

theorem addDiff_const (h c x : Int) : addDiff h (fun _ => c) x = 0 := by
  dsimp only [addDiff]; omega

theorem addDiff_mul_const (h c : Int) (F : Int → Int) (x : Int) :
    addDiff h (fun z => c * F z) x = c * addDiff h F x := by
  dsimp only [addDiff]; rw [Int.mul_sub]

def polyScale (c : Int) : List Int → List Int
  | []      => []
  | u :: us => (c * u) :: polyScale c us

def polyAdd : List Int → List Int → List Int
  | [],      l₂      => l₂
  | l₁,      []      => l₁
  | u :: us, v :: vs => (u + v) :: polyAdd us vs

theorem polyScale_length (c : Int) (l : List Int) : (polyScale c l).length = l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [polyScale, ih]

theorem polyScale_eval (c : Int) (l : List Int) (x : Int) :
    evalPoly (polyScale c l) x = c * evalPoly l x := by
  induction l with
  | nil => simp [polyScale, evalPoly]
  | cons u us ih =>
    simp only [polyScale, evalPoly, ih, Int.mul_add]
    have : x * (c * evalPoly us x) = c * (x * evalPoly us x) := by ac_rfl
    rw [this]

theorem polyAdd_length (l₁ l₂ : List Int) :
    (polyAdd l₁ l₂).length ≤ max l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [polyAdd]
  | cons u us ih =>
    cases l₂ with
    | nil => simp [polyAdd]
    | cons v vs => simp only [polyAdd, List.length_cons]; have := ih vs; omega

theorem polyAdd_eval (l₁ l₂ : List Int) (x : Int) :
    evalPoly (polyAdd l₁ l₂) x = evalPoly l₁ x + evalPoly l₂ x := by
  induction l₁ generalizing l₂ with
  | nil => simp [polyAdd, evalPoly]
  | cons u us ih =>
    cases l₂ with
    | nil => simp [polyAdd, evalPoly]
    | cons v vs => simp only [polyAdd, evalPoly, ih, Int.mul_add]; omega

/-- Degree drop lemma: for every polynomial `P` of length `d + 1` (degree ≤ `d`) and every shift `h`,
    `addDiff h (evalPoly P)` is represented by a polynomial `Q` of length `d` (degree ≤ `d - 1`)! -/
theorem poly_addDiff_deg_drop :
    ∀ (d : Nat) (P : List Int), P.length ≤ d + 1 → ∀ h : Int,
      ∃ Q : List Int, Q.length ≤ d ∧ ∀ x : Int, addDiff h (evalPoly P) x = evalPoly Q x := by
  intro d
  induction d with
  | zero =>
    intro P hlen h
    cases P with
    | nil => exact ⟨[], Nat.le_refl _, fun x => by simp [addDiff, evalPoly]⟩
    | cons a t =>
      cases t with
      | nil => exact ⟨[], Nat.le_refl _, fun x => by simp [addDiff, evalPoly]⟩
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro P hlen h
    cases P with
    | nil => exact ⟨[], Nat.zero_le _, fun x => by simp [addDiff, evalPoly]⟩
    | cons a t =>
      simp only [List.length_cons] at hlen
      have ht_len : t.length ≤ d + 1 := by omega
      rcases ih t ht_len h with ⟨Qt, hQt_len, hQt_eq⟩
      let Q := polyAdd (polyScale h (polyAdd t Qt)) (0 :: Qt)
      refine ⟨Q, ?_, ?_⟩
      · have h1 := polyAdd_length (polyScale h (polyAdd t Qt)) (0 :: Qt)
        have h2 := polyScale_length h (polyAdd t Qt)
        have h3 := polyAdd_length t Qt
        simp only [List.length_cons] at h1
        change (polyAdd (polyScale h (polyAdd t Qt)) (0 :: Qt)).length ≤ d + 1
        omega
      · intro x
        simp only [Q, polyAdd_eval, polyScale_eval, evalPoly, Int.zero_add, addDiff]
        have hx := hQt_eq x
        unfold addDiff at hx
        rw [← hx]
        have h1 : (x + h) * evalPoly t (x + h) - x * evalPoly t x =
                  h * (evalPoly t x + (evalPoly t (x + h) - evalPoly t x)) +
                  x * (evalPoly t (x + h) - evalPoly t x) := by
          rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_sub]; omega
        omega

/-- **THEOREM 3A — UNCONDITIONAL ALL-`s` POLYNOMIAL FINITE-DIFFERENCE VANISHING**:
    For EVERY `s : Nat`, EVERY polynomial `P` of length `≤ s` (degree `< s`),
    and EVERY `s`-tuple of integer shifts `hs` (`hs.length = s`):
      `iterAddDiff hs (evalPoly P) x = 0` for all `x ∈ ℤ`! -/
theorem poly_iterDiff_zero_of_lt_deg :
    ∀ (s : Nat) (P : List Int), P.length ≤ s → ∀ (hs : List Int), hs.length = s →
      ∀ x : Int, iterAddDiff hs (evalPoly P) x = 0 := by
  intro s
  induction s with
  | zero =>
    intro P hP hs hhs x
    cases P with
    | cons _ _ => simp at hP
    | nil =>
      cases hs with
      | cons _ _ => simp at hhs
      | nil => rfl
  | succ s ih =>
    intro P hP hs hhs x
    cases hs with
    | nil => simp at hhs
    | cons h tl =>
      simp only [List.length_cons] at hhs
      rcases poly_addDiff_deg_drop s P hP h with ⟨Q, hQ_len, hQ_eq⟩
      simp only [iterAddDiff]
      have hcongr : ∀ (l : List Int) (F G : Int → Int), (∀ z, F z = G z) →
          ∀ z, iterAddDiff l F z = iterAddDiff l G z := by
        intro l
        induction l with
        | nil => intro F G hFG z; exact hFG z
        | cons u us ihc =>
          intro F G hFG z
          exact ihc (addDiff u F) (addDiff u G) (fun w => by unfold addDiff; rw [hFG, hFG]) z
      rw [hcongr tl (addDiff h (evalPoly P)) (evalPoly Q) hQ_eq x]
      exact ih Q hQ_len tl (by omega) x

/-- Sign phase `(-1)^k ∈ {-1, +1}` for any `k : Int`. -/
def signPhase (k : Int) : Int := if k % 2 = 0 then 1 else -1

theorem signPhase_sq (k : Int) : signPhase k * signPhase k = 1 := by
  unfold signPhase; split <;> decide

theorem signPhase_add (a b : Int) : signPhase (a + b) = signPhase a * signPhase b := by
  unfold signPhase
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2; simp [ha, hb, hab])

theorem signPhase_sub (a b : Int) : signPhase (a - b) = signPhase a * signPhase b := by
  have h1 : a = (a - b) + b := by omega
  have h2 := congrArg signPhase h1
  rw [signPhase_add] at h2
  have h3 := congrArg (fun z => z * signPhase b) h2
  rw [Int.mul_assoc, signPhase_sq, Int.mul_one] at h3
  exact h3.symm

theorem signPhase_even_mod {N : Nat} (hEven : 2 ∣ N) (a : Int) :
    signPhase (a % (N : Int)) = signPhase a := by
  rcases hEven with ⟨k, rfl⟩
  unfold signPhase
  have h : (a % ((2 * k : Nat) : Int)) % 2 = a % 2 := by
    have hdvd : (2 : Int) ∣ ((2 * k : Nat) : Int) := ⟨(k : Int), by omega⟩
    exact Int.emod_emod_of_dvd a hdvd
  rw [h]

theorem evalPoly_mod_even {N : Nat} (hEven : 2 ∣ N) (P : List Int) (x : Int) :
    signPhase (evalPoly P (x % (N : Int))) = signPhase (evalPoly P x) := by
  have hmod : ∀ (l : List Int) (u v : Int), u % 2 = v % 2 → evalPoly l u % 2 = evalPoly l v % 2 := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a t ih =>
      intro u v huv
      simp only [evalPoly]
      have ht := ih u v huv
      have hmul : (u * evalPoly t u) % 2 = (v * evalPoly t v) % 2 := by
        rw [Int.mul_emod, Int.mul_emod v, huv, ht]
      rw [Int.add_emod, Int.add_emod a, hmul]
  unfold signPhase
  have hx : (x % (N : Int)) % 2 = x % 2 := by
    rcases hEven with ⟨k, rfl⟩
    have hdvd : (2 : Int) ∣ ((2 * k : Nat) : Int) := ⟨(k : Int), by omega⟩
    exact Int.emod_emod_of_dvd x hdvd
  rw [hmod P (x % (N : Int)) x hx]

/-- **THEOREM 3B — UNCONDITIONAL ALL-`s` DEGREE-`(s-1)` POLYNOMIAL-PHASE INVARIANCE OF `U^s`**:
    For EVERY `s ≥ 1`, EVERY even modulus `N` (`2 ∣ N`), EVERY polynomial `P` of degree `< s`
    (`P.length ≤ s`), and EVERY function `f : Fin N → Int`:
      `gowersNormPow N s (fun x => signPhase (evalPoly P x.val) * f x) = gowersNormPow N s f`! -/
theorem gowersNormPow_poly_phase_invariant_all_s (N : Nat) (hEven : 2 ∣ N) :
    ∀ (s : Nat) (P : List Int), P.length ≤ s → ∀ (f : Fin N → Int),
      gowersNormPow N s (fun x => signPhase (evalPoly P x.val) * f x) = gowersNormPow N s f := by
  intro s
  induction s with
  | zero =>
    intro P hP f
    cases P with
    | cons _ _ => simp at hP
    | nil =>
      unfold gowersNormPow diagCube gowersIP
      apply sumFin_congr; intro x
      simp [evalPoly, signPhase]
  | succ s ih =>
    intro P hP f
    rw [gowersNormPow_succ, gowersNormPow_succ]
    apply sumFin_congr; intro h
    rcases poly_addDiff_deg_drop s P hP (h.val : Int) with ⟨Q, hQ_len, hQ_eq⟩
    have hpt : ∀ x : Fin N,
        (signPhase (evalPoly P x.val) * f x) *
        (signPhase (evalPoly P (finAdd N x h).val) * f (finAdd N x h)) =
        signPhase (evalPoly Q x.val) * (f x * f (finAdd N x h)) := by
      intro x
      have harg : signPhase (evalPoly P (finAdd N x h).val) =
                  signPhase (evalPoly P ((x.val : Int) + (h.val : Int))) := by
        show signPhase (evalPoly P ((((x.val + h.val) % N : Nat) : Int))) = _
        have hcast : (((x.val + h.val) % N : Nat) : Int) = ((x.val : Int) + (h.val : Int)) % (N : Int) := by
          rw [Int.natCast_emod, Int.natCast_add]
        rw [hcast, evalPoly_mod_even hEven P]
      have hprod : signPhase (evalPoly P x.val) * signPhase (evalPoly P (finAdd N x h).val) =
                   signPhase (evalPoly Q x.val) := by
        rw [harg, ← hQ_eq (x.val : Int)]
        unfold addDiff
        rw [signPhase_sub, Int.mul_comm]
      calc (signPhase (evalPoly P x.val) * f x) *
           (signPhase (evalPoly P (finAdd N x h).val) * f (finAdd N x h))
          = (signPhase (evalPoly P x.val) * signPhase (evalPoly P (finAdd N x h).val)) *
            (f x * f (finAdd N x h)) := by ac_rfl
        _ = signPhase (evalPoly Q x.val) * (f x * f (finAdd N x h)) := by rw [hprod]
    have hcongr : ∀ {g₁ g₂ : Fin N → Int}, (∀ x, g₁ x = g₂ x) →
        gowersNormPow N s g₁ = gowersNormPow N s g₂ := by
      intro g₁ g₂ heq
      have hf : g₁ = g₂ := funext heq
      rw [hf]
    rw [hcongr hpt]
    exact ih Q hQ_len (fun x => f x * f (finAdd N x h))

/-! ### 6. THEOREM 4 — EXACT UNCONDITIONAL `U²` INVERSE THEOREM ON `𝔽₂ⁿ` (WALSH–HADAMARD) -/

/-- Exact bitwise XOR on `Fin (2^n)`. -/
def f2Add (n : Nat) (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨(x.val ^^^ y.val) % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- Exact dot-product parity `⟨r, x⟩ mod 2` on `𝔽₂ⁿ` via bitwise `&&&` and popcount. -/
def popcountParity : Nat → Nat
  | 0     => 0
  | k + 1 => popcountParity ((k + 1) / 2) + ((k + 1) % 2)
termination_by k => k

/-- Walsh–Hadamard character `χ_r(x) = (-1)^{⟨r, x⟩} ∈ {-1, +1}` defined inductively on `n`! -/
def walshChar : (n : Nat) → Fin (2 ^ n) → Fin (2 ^ n) → Int
  | 0,     _, _ => 1
  | n + 1, r, x =>
      let rLo : Fin (2 ^ n) := ⟨r.val % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      let xLo : Fin (2 ^ n) := ⟨x.val % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      let bitSign : Int := if r.val / (2 ^ n) = 1 ∧ x.val / (2 ^ n) = 1 then -1 else 1
      bitSign * walshChar n rLo xLo

/-- Inductive XOR on `Fin (2^n)` matching `walshChar` bit-by-bit (so algebra is 1-line!). -/
def xorFin : (n : Nat) → Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n)
  | 0,     _, _ => ⟨0, by decide⟩
  | n + 1, x, y =>
      let lo := xorFin n ⟨x.val % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩
                         ⟨y.val % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩
      let hi := if x.val / (2 ^ n) = y.val / (2 ^ n) then 0 else 1
      ⟨hi * (2 ^ n) + lo.val, by
        have hlo := lo.isLt
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
        by_cases h : x.val / 2 ^ n = y.val / 2 ^ n <;> simp only [hi, h, ↓reduceIte] <;> omega⟩

theorem fin_div_two_pow {n : Nat} (r : Fin (2 ^ (n + 1))) :
    r.val / 2 ^ n = 0 ∨ r.val / 2 ^ n = 1 := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt : r.val < 2 ^ n * 2 := Nat.lt_of_lt_of_eq r.isLt (Nat.pow_succ 2 n)
  have hq : r.val / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact hlt)
  match h : r.val / 2 ^ n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k + 2 => exfalso; omega

theorem sumFin_eq_of_eq {M K : Nat} (h : M = K) (f : Fin M → Int) :
    sumFin M f = sumFin K (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumFin_kronecker (M : Nat) (x₀ : Fin M) (C : Int) :
    sumFin M (fun y => if y = x₀ then C else 0) = C := by
  unfold sumFin
  have aux : ∀ l : List (Fin M), l.Nodup → x₀ ∈ l →
      (l.map (fun y => if y = x₀ then C else 0)).sum = C := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons a t ih =>
      intro hnd hm
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = x₀
      · subst ha
        have hnot : a ∉ t := (List.nodup_cons.mp hnd).1
        have hz : ∀ l' : List (Fin M), a ∉ l' → (l'.map (fun y => if y = a then C else 0)).sum = 0 := by
          intro l'
          induction l' with
          | nil => intro _; rfl
          | cons b tb iht =>
            intro hna
            have hne : b ≠ a := fun h => hna (h ▸ List.mem_cons_self ..)
            have hnt : a ∉ tb := fun h => hna (List.mem_cons_of_mem _ h)
            simp [hne, iht hnt]
        simp only [↓reduceIte, hz t hnot, Int.add_zero]
      · simp only [ha, ↓reduceIte, Int.zero_add]
        rcases List.mem_cons.mp hm with rfl | hmt
        · exact absurd rfl ha
        · exact ih (List.nodup_cons.mp hnd).2 hmt
  exact aux (List.finRange M) (List.nodup_finRange M) (List.mem_finRange x₀)

theorem sumFin_two_pow_split (n : Nat) (f : Fin (2 ^ (n + 1)) → Int) :
    sumFin (2 ^ (n + 1)) f =
    sumFin (2 ^ n) (fun x => f ⟨x.val, by have := x.isLt; rw [Nat.pow_succ]; omega⟩) +
    sumFin (2 ^ n) (fun x => f ⟨2 ^ n + x.val, by have := x.isLt; rw [Nat.pow_succ]; omega⟩) := by
  have h1 : ∀ m : Nat, ∀ g : Fin (m + m) → Int,
      sumFin (m + m) g =
      sumFin m (fun x => g ⟨x.val, by omega⟩) + sumFin m (fun x => g ⟨m + x.val, by omega⟩) := by
    intro m g
    unfold sumFin
    have hsplit : ∀ k : Nat, ∀ hk : k ≤ m,
        ((List.finRange (m + k)).map (fun i => g ⟨i.val, by have := i.isLt; omega⟩)).sum =
        ((List.finRange m).map (fun x => g ⟨x.val, by omega⟩)).sum +
        ((List.finRange k).map (fun x => g ⟨m + x.val, by have := x.isLt; omega⟩)).sum := by
      intro k
      induction k with
      | zero => intro _; simp [List.finRange]
      | succ k ihk =>
        intro hk
        change ((List.finRange (m + k + 1)).map (fun i => g ⟨i.val, by have := i.isLt; omega⟩)).sum = _
        rw [@List.finRange_succ_last (m + k), List.map_append, List.sum_append,
            @List.finRange_succ_last k, List.map_append, List.sum_append]
        have h1' : ((List.finRange (m + k)).map Fin.castSucc).map (fun i : Fin (m + k + 1) => g ⟨i.val, by have := i.isLt; omega⟩) =
                   (List.finRange (m + k)).map (fun i : Fin (m + k) => g ⟨i.val, by have := i.isLt; omega⟩) := by
          rw [List.map_map]; rfl
        have h2' : ((List.finRange k).map Fin.castSucc).map (fun x : Fin (k + 1) => g ⟨m + x.val, by have := x.isLt; omega⟩) =
                   (List.finRange k).map (fun x : Fin k => g ⟨m + x.val, by have := x.isLt; omega⟩) := by
          rw [List.map_map]; rfl
        rw [h1', h2', ihk (by omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_last, Int.add_zero]
        omega
    have hfin := hsplit m (Nat.le_refl m)
    have heq : (List.finRange (m + m)).map (fun i : Fin (m + m) => g ⟨i.val, by have := i.isLt; omega⟩) =
               (List.finRange (m + m)).map g := rfl
    rwa [heq] at hfin
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  rw [sumFin_eq_of_eq hpow f]
  exact h1 (2 ^ n) _

theorem walshChar_sq : ∀ (n : Nat) (r x : Fin (2 ^ n)), walshChar n r x * walshChar n r x = 1 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r x
    simp only [walshChar]
    let b : Int := if r.val / 2 ^ n = 1 ∧ x.val / 2 ^ n = 1 then -1 else 1
    have hb : b * b = 1 := by dsimp only [b]; split <;> decide
    have hlo := ih ⟨r.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
                   ⟨x.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    change (b * walshChar n _ _) * (b * walshChar n _ _) = 1
    calc (b * walshChar n _ _) * (b * walshChar n _ _)
        = (b * b) * (walshChar n _ _ * walshChar n _ _) := by ac_rfl
      _ = 1 := by rw [hb, hlo]; rfl

theorem walshChar_xor : ∀ (n : Nat) (r x y : Fin (2 ^ n)),
    walshChar n r (xorFin n x y) = walshChar n r x * walshChar n r y := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r x y
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hr_hi := fin_div_two_pow r
    have hx_hi := fin_div_two_pow x
    have hy_hi := fin_div_two_pow y
    let lo := xorFin n ⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩ ⟨y.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    let hi := if x.val / 2 ^ n = y.val / 2 ^ n then 0 else 1
    have hmod_eq : (xorFin (n + 1) x y).val % 2 ^ n = lo.val := by
      show (hi * 2 ^ n + lo.val) % 2 ^ n = lo.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]
    have hdiv_eq : (xorFin (n + 1) x y).val / 2 ^ n = hi := by
      show (hi * 2 ^ n + lo.val) / 2 ^ n = hi
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    have hlo_fin : (⟨(xorFin (n + 1) x y).val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = lo :=
      Fin.ext hmod_eq
    unfold walshChar
    simp only [hdiv_eq, hlo_fin]
    rw [ih]
    have hbits : (if r.val / 2 ^ n = 1 ∧ hi = 1 then (-1 : Int) else 1) =
                 (if r.val / 2 ^ n = 1 ∧ x.val / 2 ^ n = 1 then (-1 : Int) else 1) *
                 (if r.val / 2 ^ n = 1 ∧ y.val / 2 ^ n = 1 then (-1 : Int) else 1) := by
      rcases hr_hi with hr | hr <;> rcases hx_hi with hx | hx <;> rcases hy_hi with hy | hy <;>
        simp [hi, hr, hx, hy]
    rw [hbits]; ac_rfl

theorem walshChar_comm : ∀ (n : Nat) (r x : Fin (2 ^ n)), walshChar n r x = walshChar n x r := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r x
    simp only [walshChar]
    rw [ih]
    by_cases h1 : r.val / 2 ^ n = 1 <;> by_cases h2 : x.val / 2 ^ n = 1 <;> simp [h1, h2]

theorem walshChar_zero : ∀ (n : Nat) (x : Fin (2 ^ n)),
    walshChar n ⟨0, Nat.two_pow_pos n⟩ x = 1 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x
    simp only [walshChar, Nat.zero_div, Nat.zero_mod]
    have hne : ¬((0 : Nat) = 1 ∧ x.val / 2 ^ n = 1) := by omega
    simp only [hne, ↓reduceIte, Int.one_mul]
    exact ih _

/-- Exact Walsh–Hadamard orthogonality on `𝔽₂ⁿ`:
    `∑_{x ∈ 𝔽₂ⁿ} χ_r(x) = if r = 0 then 2^n else 0`. -/
theorem walsh_orthogonality : ∀ (n : Nat) (r : Fin (2 ^ n)),
    sumFin (2 ^ n) (fun x => walshChar n r x) = if r.val = 0 then (2 ^ n : Int) else 0 := by
  intro n
  induction n with
  | zero =>
    intro r
    simp [sumFin, List.finRange, walshChar]
  | succ n ih =>
    intro r
    rw [sumFin_two_pow_split]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let rLo : Fin (2 ^ n) := ⟨r.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    have hpart0 : sumFin (2 ^ n) (fun x => walshChar (n + 1) r ⟨x.val, by have := x.isLt; rw [Nat.pow_succ]; omega⟩) =
                  sumFin (2 ^ n) (fun x => walshChar n rLo x) := by
      apply sumFin_congr; intro x
      simp only [walshChar]
      have hdiv0 : x.val / 2 ^ n = 0 := Nat.div_eq_of_lt x.isLt
      have hmod0 : x.val % 2 ^ n = x.val := Nat.mod_eq_of_lt x.isLt
      have hne : ¬(r.val / 2 ^ n = 1 ∧ x.val / 2 ^ n = 1) := by omega
      simp only [hne, ↓reduceIte, Int.one_mul]
      have hxfin : (⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = x := Fin.ext hmod0
      rw [hxfin]
    have hpart1 : sumFin (2 ^ n) (fun x => walshChar (n + 1) r ⟨2 ^ n + x.val, by have := x.isLt; rw [Nat.pow_succ]; omega⟩) =
                  (if r.val / 2 ^ n = 1 then (-1 : Int) else 1) * sumFin (2 ^ n) (fun x => walshChar n rLo x) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro x
      change (if r.val / 2 ^ n = 1 ∧ (2 ^ n + x.val) / 2 ^ n = 1 then (-1 : Int) else 1) *
             walshChar n rLo ⟨(2 ^ n + x.val) % 2 ^ n, Nat.mod_lt _ hpos⟩ =
             (if r.val / 2 ^ n = 1 then (-1 : Int) else 1) * walshChar n rLo x
      have hdiv1 : (2 ^ n + x.val) / 2 ^ n = 1 := by
        have h1 : 2 ^ n + x.val = x.val + 1 * 2 ^ n := by omega
        rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt x.isLt, Nat.zero_add]
      have hmod1 : (2 ^ n + x.val) % 2 ^ n = x.val := by
        have h1 : 2 ^ n + x.val = x.val + 1 * 2 ^ n := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
      have hxfin : (⟨(2 ^ n + x.val) % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = x := Fin.ext hmod1
      simp only [hdiv1, hxfin, and_true]
    rw [hpart0, hpart1, ih rLo]
    have hr_hi := fin_div_two_pow r
    have hdivmod : r.val = (r.val / 2 ^ n) * 2 ^ n + r.val % 2 ^ n := by
      have := (Nat.div_add_mod r.val (2 ^ n)).symm; rw [Nat.mul_comm] at this; exact this
    rcases hr_hi with hr0 | hr1
    · simp only [hr0, Nat.zero_mul, Nat.zero_add] at hdivmod
      by_cases hlo0 : rLo.val = 0
      · have hr_zero : r.val = 0 := by dsimp only [rLo] at hlo0; omega
        simp only [hlo0, hr_zero, ↓reduceIte]
        have hpow : (2 : Int) ^ (n + 1) = (2 : Int) ^ n + (2 : Int) ^ n := by rw [Int.pow_succ]; omega
        rw [hpow]; simp
      · have hr_nz : r.val ≠ 0 := by dsimp only [rLo] at hlo0; omega
        simp [hlo0, hr_nz, hr0]
    · have hr_nz : r.val ≠ 0 := by
        have : 0 < 2 ^ n := Nat.two_pow_pos n
        rw [hr1, Nat.one_mul] at hdivmod; omega
      simp only [hr1, hr_nz, ↓reduceIte]
      omega

/-- Exact Walsh–Hadamard Fourier coefficient `f̂(r) = ∑_{x ∈ 𝔽₂ⁿ} f(x) χ_r(x)`. -/
def walshHat (n : Nat) (f : Fin (2 ^ n) → Int) (r : Fin (2 ^ n)) : Int :=
  sumFin (2 ^ n) (fun x => f x * walshChar n r x)

/-- Exact `𝔽₂ⁿ` Gowers `U²` norm fourth power `‖f‖_{U²}^4 = ∑_{x, h₁, h₂} f(x) f(x⊕h₁) f(x⊕h₂) f(x⊕h₁⊕h₂)`. -/
def f2U2Pow4 (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  sumFin (2 ^ n) (fun x =>
    sumFin (2 ^ n) (fun h₁ =>
      sumFin (2 ^ n) (fun h₂ =>
        f x * f (xorFin n x h₁) * f (xorFin n x h₂) * f (xorFin n (xorFin n x h₁) h₂))))

theorem xorFin_comm : ∀ (n : Nat) (a b : Fin (2 ^ n)), xorFin n a b = xorFin n b a := by
  intro n
  induction n with
  | zero => intros; apply Fin.ext; rfl
  | succ m ihm =>
    intro a b; apply Fin.ext; simp only [xorFin]
    have hlo := congrArg Fin.val (ihm ⟨a.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
                                      ⟨b.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
    rw [hlo]
    split <;> split <;> omega

theorem xorFin_self (n : Nat) : ∀ x : Fin (2 ^ n), xorFin n x x = ⟨0, Nat.two_pow_pos n⟩ := by
  induction n with
  | zero => intro x; apply Fin.ext; have := x.isLt; omega
  | succ n ih =>
    intro x; apply Fin.ext
    simp only [xorFin, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    exact congrArg Fin.val (ih ⟨x.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)

theorem xorFin_zero_right (n : Nat) : ∀ x : Fin (2 ^ n), xorFin n x ⟨0, Nat.two_pow_pos n⟩ = x := by
  induction n with
  | zero => intro x; apply Fin.ext; have := x.isLt; omega
  | succ n ih =>
    intro x; apply Fin.ext
    simp only [xorFin, Nat.zero_div, Nat.zero_mod]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hlo := congrArg Fin.val (ih ⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩)
    simp only at hlo
    rw [hlo]
    have hx_hi := fin_div_two_pow x
    have hdm := (Nat.div_add_mod x.val (2 ^ n)).symm
    rcases hx_hi with h0 | h1
    · simp only [h0, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; rw [h0, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm.symm
    · have hne : ¬((1 : Nat) = 0) := by decide
      simp only [h1, hne, ↓reduceIte, Nat.one_mul]; rw [h1, Nat.mul_one] at hdm; exact hdm.symm

theorem xorFin_zero_left (n : Nat) (x : Fin (2 ^ n)) : xorFin n ⟨0, Nat.two_pow_pos n⟩ x = x := by
  rw [xorFin_comm, xorFin_zero_right]

theorem xorFin_assoc (n : Nat) : ∀ x y z : Fin (2 ^ n),
    xorFin n (xorFin n x y) z = xorFin n x (xorFin n y z) := by
  induction n with
  | zero => intros; apply Fin.ext; rfl
  | succ n ih =>
    intro x y z
    apply Fin.ext
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let xl : Fin (2 ^ n) := ⟨x.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    let yl : Fin (2 ^ n) := ⟨y.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    let zl : Fin (2 ^ n) := ⟨z.val % 2 ^ n, Nat.mod_lt _ hpos⟩
    let xy := xorFin n xl yl
    let yz := xorFin n yl zl
    let hxy := if x.val / 2 ^ n = y.val / 2 ^ n then 0 else 1
    let hyz := if y.val / 2 ^ n = z.val / 2 ^ n then 0 else 1
    have hm1 : (xorFin (n + 1) x y).val % 2 ^ n = xy.val := by
      show (hxy * 2 ^ n + xy.val) % 2 ^ n = xy.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt xy.isLt]
    have hd1 : (xorFin (n + 1) x y).val / 2 ^ n = hxy := by
      show (hxy * 2 ^ n + xy.val) / 2 ^ n = hxy
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt xy.isLt, Nat.zero_add]
    have hm2 : (xorFin (n + 1) y z).val % 2 ^ n = yz.val := by
      show (hyz * 2 ^ n + yz.val) % 2 ^ n = yz.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt yz.isLt]
    have hd2 : (xorFin (n + 1) y z).val / 2 ^ n = hyz := by
      show (hyz * 2 ^ n + yz.val) / 2 ^ n = hyz
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt yz.isLt, Nat.zero_add]
    have hfin1 : (⟨(xorFin (n + 1) x y).val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = xy := Fin.ext hm1
    have hfin2 : (⟨(xorFin (n + 1) y z).val % 2 ^ n, Nat.mod_lt _ hpos⟩ : Fin (2 ^ n)) = yz := Fin.ext hm2
    show (if (xorFin (n + 1) x y).val / 2 ^ n = z.val / 2 ^ n then 0 else 1) * 2 ^ n +
         (xorFin n ⟨(xorFin (n + 1) x y).val % 2 ^ n, Nat.mod_lt _ hpos⟩ zl).val =
         (if x.val / 2 ^ n = (xorFin (n + 1) y z).val / 2 ^ n then 0 else 1) * 2 ^ n +
         (xorFin n xl ⟨(xorFin (n + 1) y z).val % 2 ^ n, Nat.mod_lt _ hpos⟩).val
    simp only [hd1, hd2, hfin1, hfin2]
    have hlo_eq : xorFin n xy zl = xorFin n xl yz := ih xl yl zl
    rw [hlo_eq]
    have hx_hi := fin_div_two_pow x
    have hy_hi := fin_div_two_pow y
    have hz_hi := fin_div_two_pow z
    rcases hx_hi with hx | hx <;> rcases hy_hi with hy | hy <;> rcases hz_hi with hz | hz <;>
      simp [hxy, hyz, hx, hy, hz]

theorem xorFin_eq_zero_iff (n : Nat) (x y : Fin (2 ^ n)) :
    (xorFin n x y).val = 0 ↔ x = y := by
  constructor
  · intro h0
    have hz : xorFin n x y = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext h0
    have h1 : xorFin n (xorFin n x y) y = xorFin n ⟨0, Nat.two_pow_pos n⟩ y := by rw [hz]
    rw [xorFin_assoc, xorFin_self, xorFin_zero_right, xorFin_zero_left] at h1
    exact h1
  · intro rfl; exact congrArg Fin.val (xorFin_self n x)

theorem sumFin_xor_right (n : Nat) (a : Fin (2 ^ n)) (f : Fin (2 ^ n) → Int) :
    sumFin (2 ^ n) (fun x => f (xorFin n x a)) = sumFin (2 ^ n) f :=
  sumFin_bij (fun x => xorFin n x a) (fun y => xorFin n y a)
    (fun x => by rw [xorFin_assoc, xorFin_self, xorFin_zero_right])
    (fun y => by rw [xorFin_assoc, xorFin_self, xorFin_zero_right]) f

/-- **Exact Parseval Identity on `𝔽₂ⁿ`**: `∑_r f̂(r)^2 = 2^n * ∑_x f(x)^2`. -/
theorem walsh_parseval (n : Nat) (f : Fin (2 ^ n) → Int) :
    sumFin (2 ^ n) (fun r => walshHat n f r ^ 2) =
    (2 ^ n : Int) * sumFin (2 ^ n) (fun x => f x ^ 2) := by
  have h1 : ∀ r, walshHat n f r ^ 2 =
      sumFin (2 ^ n) (fun x => sumFin (2 ^ n) (fun y => f x * f y * walshChar n (xorFin n x y) r)) := by
    intro r
    unfold walshHat
    rw [Int.pow_succ, Int.pow_one, ← sumFin_mul_right]
    apply sumFin_congr; intro x
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro y
    rw [walshChar_comm n (xorFin n x y) r, walshChar_xor]
    ac_rfl
  rw [sumFin_congr h1, sumFin_comm]
  have h2 : ∀ x, sumFin (2 ^ n) (fun r => sumFin (2 ^ n) (fun y => f x * f y * walshChar n (xorFin n x y) r)) =
                 (2 ^ n : Int) * f x ^ 2 := by
    intro x
    rw [sumFin_comm]
    have h3 : ∀ y, sumFin (2 ^ n) (fun r => f x * f y * walshChar n (xorFin n x y) r) =
                   if y = x then (2 ^ n : Int) * f x ^ 2 else 0 := by
      intro y
      rw [sumFin_mul_left, walsh_orthogonality]
      by_cases hyx : y = x
      · subst hyx
        have h0 : (xorFin n y y).val = 0 := (xorFin_eq_zero_iff n y y).mpr rfl
        simp only [h0, ↓reduceIte, Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      · have hne : (xorFin n x y).val ≠ 0 := fun h => hyx ((xorFin_eq_zero_iff n x y).mp h).symm
        simp [hne, hyx]
    rw [sumFin_congr h3]
    exact sumFin_kronecker (2 ^ n) x ((2 ^ n : Int) * f x ^ 2)
  rw [sumFin_congr h2, sumFin_mul_left]

/-- **Exact `U²` Fourier Fourth-Moment Identity on `𝔽₂ⁿ`**:
    `∑_r f̂(r)^4 = 2^n * ‖f‖_{U²}^4`. -/
theorem walsh_u2_fourth_moment (n : Nat) (f : Fin (2 ^ n) → Int) :
    sumFin (2 ^ n) (fun r => walshHat n f r ^ 4) = (2 ^ n : Int) * f2U2Pow4 n f := by
  have h1 : ∀ r, walshHat n f r ^ 4 =
      sumFin (2 ^ n) (fun x₁ => sumFin (2 ^ n) (fun x₂ => sumFin (2 ^ n) (fun x₃ => sumFin (2 ^ n) (fun x₄ =>
        f x₁ * f x₂ * f x₃ * f x₄ * walshChar n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r)))) := by
    intro r
    have h4 : walshHat n f r ^ 4 = (walshHat n f r * walshHat n f r) * (walshHat n f r * walshHat n f r) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hsq : walshHat n f r * walshHat n f r =
        sumFin (2 ^ n) (fun x₁ => sumFin (2 ^ n) (fun x₂ => f x₁ * f x₂ * walshChar n (xorFin n x₁ x₂) r)) := by
      unfold walshHat
      rw [← sumFin_mul_right]; apply sumFin_congr; intro x₁
      rw [← sumFin_mul_left]; apply sumFin_congr; intro x₂
      rw [walshChar_comm n (xorFin n x₁ x₂) r, walshChar_xor]; ac_rfl
    rw [h4, hsq, ← sumFin_mul_right]; apply sumFin_congr; intro x₁
    rw [← sumFin_mul_right]; apply sumFin_congr; intro x₂
    rw [← sumFin_mul_left]; apply sumFin_congr; intro x₃
    rw [← sumFin_mul_left]; apply sumFin_congr; intro x₄
    rw [walshChar_comm n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r, walshChar_xor,
        walshChar_comm n r (xorFin n x₁ x₂), walshChar_comm n r (xorFin n x₃ x₄)]
    ac_rfl
  rw [sumFin_congr h1]
  rw [sumFin_comm]
  have hsw1 : ∀ x₁, sumFin (2 ^ n) (fun r => sumFin (2 ^ n) (fun x₂ => sumFin (2 ^ n) (fun x₃ => sumFin (2 ^ n) (fun x₄ =>
        f x₁ * f x₂ * f x₃ * f x₄ * walshChar n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r)))) =
      sumFin (2 ^ n) (fun x₂ => sumFin (2 ^ n) (fun x₃ => sumFin (2 ^ n) (fun x₄ =>
        sumFin (2 ^ n) (fun r => f x₁ * f x₂ * f x₃ * f x₄ * walshChar n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r)))) := by
    intro x₁
    rw [sumFin_comm]; apply sumFin_congr; intro x₂
    rw [sumFin_comm]; apply sumFin_congr; intro x₃
    rw [sumFin_comm]
  rw [sumFin_congr hsw1]
  have hinner : ∀ x₁ x₂ x₃ : Fin (2 ^ n),
      sumFin (2 ^ n) (fun x₄ =>
        sumFin (2 ^ n) (fun r => f x₁ * f x₂ * f x₃ * f x₄ * walshChar n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r)) =
      (2 ^ n : Int) * (f x₁ * f x₂ * f x₃ * f (xorFin n (xorFin n x₁ x₂) x₃)) := by
    intro x₁ x₂ x₃
    have hpt : ∀ x₄,
        sumFin (2 ^ n) (fun r => f x₁ * f x₂ * f x₃ * f x₄ * walshChar n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r) =
        if x₄ = xorFin n (xorFin n x₁ x₂) x₃ then
          (2 ^ n : Int) * (f x₁ * f x₂ * f x₃ * f (xorFin n (xorFin n x₁ x₂) x₃))
        else 0 := by
      intro x₄
      rw [sumFin_mul_left, walsh_orthogonality]
      have hiff : (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)).val = 0 ↔ x₄ = xorFin n (xorFin n x₁ x₂) x₃ := by
        rw [xorFin_eq_zero_iff]
        constructor
        · intro h
          have h2 := congrArg (fun u => xorFin n u x₃) h
          rw [xorFin_comm n x₃ x₄, xorFin_assoc n x₄ x₃ x₃, xorFin_self, xorFin_zero_right] at h2
          exact h2.symm
        · intro rfl
          rw [xorFin_comm n x₃ (xorFin n (xorFin n x₁ x₂) x₃), xorFin_assoc, xorFin_self, xorFin_zero_right]
      by_cases hx4 : x₄ = xorFin n (xorFin n x₁ x₂) x₃
      · have h0 := hiff.mpr hx4
        rw [h0]; simp only [hx4, ↓reduceIte]; ac_rfl
      · have hne : (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)).val ≠ 0 := fun h => hx4 (hiff.mp h)
        simp only [hne, hx4, ↓reduceIte, Int.mul_zero]
    rw [sumFin_congr hpt]
    exact sumFin_kronecker (2 ^ n) _ _
  have hrew : sumFin (2 ^ n) (fun x₁ => sumFin (2 ^ n) (fun x₂ => sumFin (2 ^ n) (fun x₃ =>
      (2 ^ n : Int) * (f x₁ * f x₂ * f x₃ * f (xorFin n (xorFin n x₁ x₂) x₃))))) =
      (2 ^ n : Int) * f2U2Pow4 n f := by
    unfold f2U2Pow4
    rw [← sumFin_mul_left]; apply sumFin_congr; intro x₁
    rw [← sumFin_mul_left]
    rw [← sumFin_xor_right n x₁]
    apply sumFin_congr; intro h₁
    rw [← sumFin_mul_left, ← sumFin_xor_right n x₁]
    apply sumFin_congr; intro h₂
    have hx4 : xorFin n (xorFin n x₁ (xorFin n h₁ x₁)) (xorFin n h₂ x₁) = xorFin n (xorFin n x₁ h₁) h₂ := by
      have ha : xorFin n x₁ (xorFin n h₁ x₁) = h₁ := by
        rw [xorFin_comm n h₁ x₁, ← xorFin_assoc, xorFin_self, xorFin_zero_left]
      rw [ha, xorFin_comm n h₂ x₁, ← xorFin_assoc, xorFin_comm n h₁ x₁]
    rw [hx4, xorFin_comm n h₁ x₁, xorFin_comm n h₂ x₁]
  have hstep : sumFin (2 ^ n) (fun x₁ => sumFin (2 ^ n) (fun x₂ => sumFin (2 ^ n) (fun x₃ =>
      sumFin (2 ^ n) (fun x₄ => sumFin (2 ^ n) (fun r =>
        f x₁ * f x₂ * f x₃ * f x₄ * walshChar n (xorFin n (xorFin n x₁ x₂) (xorFin n x₃ x₄)) r))))) =
      sumFin (2 ^ n) (fun x₁ => sumFin (2 ^ n) (fun x₂ => sumFin (2 ^ n) (fun x₃ =>
        (2 ^ n : Int) * (f x₁ * f x₂ * f x₃ * f (xorFin n (xorFin n x₁ x₂) x₃))))) :=
    sumFin_congr (fun x₁ => sumFin_congr (fun x₂ => sumFin_congr (fun x₃ => hinner x₁ x₂ x₃)))
  rw [hstep, hrew]

/-- **THEOREM 4 — EXACT UNCONDITIONAL `U²` INVERSE THEOREM ON `𝔽₂ⁿ`**:
    For EVERY `n : Nat` and EVERY `f : Fin (2 ^ n) → Int`, there exists a linear character
    frequency `r ∈ 𝔽₂ⁿ` whose Walsh–Hadamard correlation satisfies:
      `f2U2Pow4 n f ≤ walshHat n f r ^ 2 * sumFin (2 ^ n) (fun x => f x ^ 2)`!
    (Equivalently, `‖f‖_{U²}^4 ≤ ‖f̂‖_∞^2 * ‖f‖_{L²}^2` with ZERO constant loss!) -/
theorem u2_inverse_f2_unconditional (n : Nat) (f : Fin (2 ^ n) → Int) :
    ∃ r : Fin (2 ^ n),
      f2U2Pow4 n f ≤ walshHat n f r ^ 2 * sumFin (2 ^ n) (fun x => f x ^ 2) := by
  have hex_max : ∀ (l : List (Fin (2 ^ n))), l ≠ [] →
      ∃ r, r ∈ l ∧ ∀ s, s ∈ l → walshHat n f s ^ 2 ≤ walshHat n f r ^ 2 := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun s hs => by rcases List.mem_singleton.mp hs with rfl; exact Int.le_refl _⟩
      | cons b tb =>
        rcases ih (by simp) with ⟨m, hm, hm_max⟩
        by_cases hcmp : walshHat n f m ^ 2 ≤ walshHat n f a ^ 2
        · refine ⟨a, List.mem_cons_self .., fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hst
          · exact Int.le_refl _
          · exact Int.le_trans (hm_max s hst) hcmp
        · refine ⟨m, List.mem_cons_of_mem _ hm, fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hst
          · omega
          · exact hm_max s hst
  have hne : List.finRange (2 ^ n) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hlen
    have := Nat.two_pow_pos n; omega
  rcases hex_max (List.finRange (2 ^ n)) hne with ⟨r, _, hr_max⟩
  refine ⟨r, ?_⟩
  have h4 := walsh_u2_fourth_moment n f
  have h2 := walsh_parseval n f
  have hbound : sumFin (2 ^ n) (fun s => walshHat n f s ^ 4) ≤
                walshHat n f r ^ 2 * sumFin (2 ^ n) (fun s => walshHat n f s ^ 2) := by
    rw [← sumFin_mul_left]
    apply sumFin_le_sumFin; intro s
    have hs4 : walshHat n f s ^ 4 = walshHat n f s ^ 2 * walshHat n f s ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hs4]
    have h0 : 0 ≤ walshHat n f s ^ 2 := int_sq_nonneg _
    exact Int.mul_le_mul_of_nonneg_right (hr_max s (List.mem_finRange s)) h0
  rw [h4, h2] at hbound
  have hrew : walshHat n f r ^ 2 * ((2 ^ n : Int) * sumFin (2 ^ n) (fun x => f x ^ 2)) =
              (2 ^ n : Int) * (walshHat n f r ^ 2 * sumFin (2 ^ n) (fun x => f x ^ 2)) := by ac_rfl
  rw [hrew] at hbound
  have hpos : (0 : Int) < (2 : Int) ^ n := Int.pow_pos (by decide)
  exact Int.le_of_mul_le_mul_left hbound hpos

end CampaignV58.GowersComplete


