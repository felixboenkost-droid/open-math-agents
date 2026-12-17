/-
Copyright 2026 felixboenkost-droid
Licensed under the Apache License, Version 2.0. See the repository LICENSE.
-/
import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A necessary condition for AME(12,10)

This file proves a purity and a Schmidt rank bound from the actual
OpenQuantumProblem35.IsAME definition. It does not settle existence.
It does not invoke any of the unproved benchmark statements.
-/

noncomputable section

/- Walsh orthogonality for binary strings, with complex coefficients. -/
namespace TenLevel
open Finset
open scoped BigOperators ComplexConjugate

abbrev Bit := ZMod 2
abbrev Bits (ι : Type) := ι → Bit

def sgn (x : Bit) : ℂ := if x = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := if_pos rfl
@[simp] theorem sgn_one : sgn 1 = -1 := if_neg one_ne_zero

theorem bit_add (a : Bit) : a+a=0 := by
  fin_cases a <;> decide

theorem bit_cases : ∀ a : Bit, a=0 ∨ a=1 := by decide

theorem sgn_add (a b : Bit) : sgn (a+b) = sgn a * sgn b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [bit_add]

@[simp] theorem conj_sgn (a : Bit) : conj (sgn a) = sgn a := by
  unfold sgn
  split <;> simp

variable {ι : Type}

theorem twice (x : Bits ι) : x+x=0 := by
  funext i
  exact bit_add (x i)

theorem shift_twice (x y : Bits ι) : x + y + y = x := by rw [add_assoc, twice, add_zero]

variable [Fintype ι]

def ch (x y : Bits ι) : ℂ := ∏ i, sgn (x i * y i)

theorem ch_symm (x y : Bits ι) : ch x y = ch y x := by
  simp [ch, mul_comm]

@[simp] theorem ch_zero (x : Bits ι) : ch x 0 = 1 := by simp [ch]

@[simp] theorem zero_ch (x : Bits ι) : ch 0 x = 1 := by simp [ch]

@[simp] theorem conj_ch (x y : Bits ι) : conj (ch x y) = ch x y := by simp [ch]

theorem ch_add (x y z : Bits ι) : ch x (y+z) = ch x y * ch x z := by
  simp only [ch, Pi.add_apply, mul_add, sgn_add, prod_mul_distrib]

theorem add_ch (x y z : Bits ι) : ch (x+y) z = ch x z * ch y z := by
  simp only [ch, Pi.add_apply, add_mul, sgn_add, prod_mul_distrib]

variable [DecidableEq ι]

theorem sum_ch (x : Bits ι) :
    ∑ y, ch y x = if x=0 then (Fintype.card (Bits ι) : ℂ) else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    let e : Bits ι := Pi.single i 1
    have he : ch e x = -1 := by
      unfold ch
      rw [prod_eq_single i]
      · have ho : x i = 1 := by
          exact (bit_cases (x i)).resolve_left hi
        simp [e, ho]
      · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
      · simp
    have hh : ∑ y, ch y x = ∑ y, -ch y x := by
      symm
      refine Fintype.sum_equiv (Equiv.addRight e) _ _ ?_
      intro y
      change -ch y x = ch (y+e) x
      rw [add_ch, he, mul_neg_one]
    rw [sum_neg_distrib] at hh
    linear_combination hh / 2

theorem walsh_kernel (x y : Bits ι) :
    ∑ v, ch v x * ch v y =
      if x=y then (Fintype.card (Bits ι) : ℂ) else 0 := by
  simp_rw [← ch_add]
  have h : x+y=0 ↔ x=y := by
    constructor
    · intro he
      simpa only [shift_twice,zero_add] using congrArg (· + y) he
    · rintro rfl; apply twice
  rw [sum_ch, if_congr h rfl rfl]

end TenLevel

/- Exact two-copy identities, for arbitrary amplitudes and arbitrary finite environments. -/
namespace TenLevel
open Finset
open scoped BigOperators ComplexConjugate

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Binary reduced density, with the environment summed out. -/
def rho (ψ : Bits ι → J → ℂ) (x y : Bits ι) := ∑ t, ψ x t * conj (ψ y t)

omit [Fintype ι] [DecidableEq ι] in
theorem rho_symm (ψ : Bits ι → J → ℂ) (x y : Bits ι) :
    conj (rho ψ x y) = rho ψ y x := by simp [rho, mul_comm]

def moment (ψ : Bits ι → J → ℂ) (a b : Bits ι) : ℂ :=
  ∑ x, ch b x * rho ψ (x + a) x

theorem walsh_square (f : Bits ι → ℂ) (u : Bits ι) :
    ∑ b, ch b u * (Complex.normSq (∑ x, ch b x * f x) : ℂ) =
    (Fintype.card (Bits ι) : ℂ) * ∑ x, f x * conj (f (x+u)) := by
  simp only [← Complex.mul_conj, map_sum, map_mul, conj_ch, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro x
  rw [sum_comm]
  have e (y : Bits ι) : ∑ b, ch b u * (ch b x * f x * (ch b y * conj (f y))) =
      if x+u=y then (Fintype.card (Bits ι) : ℂ) * (f x * conj (f y)) else 0 := by
    calc
      _ = (∑ b, ch b (x+u) * ch b y) * (f x * conj (f y)) := by
          rw [sum_mul]
          apply Fintype.sum_congr
          intro b
          rw [ch_add]; ring
      _ = _ := by rw [walsh_kernel]; split <;> simp
  simp_rw [e]
  rw [Fintype.sum_ite_eq]

def twist (s : Bool) (x : Bits ι) : Bits ι := if s then x else 0

def partner (s : Bool) (ψ : Bits ι → J → ℂ) (u x : Bits ι) (t : J) : ℂ :=
  if s then ψ (x+u) t else conj (ψ (x+u) t)

omit [Fintype ι] [DecidableEq ι] in
theorem twist_rho (s : Bool) (ψ : Bits ι → J → ℂ) (a x u : Bits ι) :
    conj (rho ψ (x+(u+twist s a)+a) (x+(u+twist s a))) =
      ∑ t, partner s ψ u (x+a) t * conj (partner s ψ u x t) := by
  cases s
  · have eq : x+u+a=x+a+u := by ac_rfl
    simp [twist, rho, partner, eq]
  · have eq : x+(u+a)=x+a+u := by ac_rfl
    have eq' : x+(u+a)+a=x+u := by rw [← add_assoc,shift_twice]
    rw [rho_symm]
    simp only [twist, if_true]
    rw [eq', eq]
    simp [rho, partner]

/-- A Walsh transform of all the squared Pauli moments is an explicit sum of squares. -/
theorem transform_square (s : Bool) (ψ : Bits ι → J → ℂ) (u v : Bits ι) :
    ∑ a, ∑ b, (ch v a * ch b (u + twist s a)) * (Complex.normSq (moment ψ a b) : ℂ) =
      (Fintype.card (Bits ι) : ℂ) *
        ∑ t, ∑ r, (Complex.normSq (∑ y, ch v y * (ψ y t * partner s ψ u y r)) : ℂ) := by
  have ha (a : Bits ι) :
      ∑ b, (ch v a * ch b (u + twist s a)) * (Complex.normSq (moment ψ a b) : ℂ) =
        (Fintype.card (Bits ι) : ℂ) *
          ∑ x, ch v a * (rho ψ (x+a) x * ∑ r, partner s ψ u (x+a) r * conj (partner s ψ u x r)) := by
    simp only [mul_assoc (ch v a), ← mul_sum]
    rw [show (∑ b, ch b (u + twist s a) * (Complex.normSq (moment ψ a b) : ℂ)) =
        _ from walsh_square (fun x => rho ψ (x+a) x) (u+twist s a)]
    simp_rw [twist_rho]
    ring
  simp_rw [ha]
  rw [← mul_sum, sum_comm]
  congr 1
  let m (x y : Bits ι) (t r : J) :=
    ch v y * (ψ y t * partner s ψ u y r) * conj (ch v x * (ψ x t * partner s ψ u x r))
  calc
    _ = ∑ x, ∑ y, ∑ t, ∑ r, m x y t r := by
      apply Fintype.sum_congr
      intro x
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
      intro a
      change _ = ∑ t, ∑ r, m x (x+a) t r
      simp only [rho, sum_mul]
      simp only [mul_sum]
      apply Fintype.sum_congr
      intro t
      apply Fintype.sum_congr
      intro r
      have hh : ch v x * ch v x = 1 := by rw [← ch_add, twice, ch_zero]
      simp only [m, map_mul, conj_ch, ch_add]
      linear_combination -(ch v a * ψ (x+a) t * partner s ψ u (x+a) r * conj (ψ x t) *
        conj (partner s ψ u x r)) * hh
    _ = ∑ t, ∑ r, (Complex.normSq (∑ y, ch v y * (ψ y t * partner s ψ u y r)) : ℂ) := by
      simp_rw [← Complex.mul_conj, map_sum, sum_mul, mul_sum]
      unfold m
      exact Finset.sum_comm.trans (by
        simp_rw [Finset.sum_comm (γ := Bits ι) (α := J)])
end TenLevel

/- Generating the binary Pauli-weight characters. -/
namespace TenLevel
open Finset Polynomial
open scoped BigOperators ComplexConjugate

abbrev Letter := Bit × Bit
abbrev Word (ι : Type) := ι → Letter
def cost (p : Letter) := if p = 0 then 0 else 1
def link (p q : Letter) := sgn (p.1 * q.2 + p.2 * q.1)
def term (p q : Letter) : ℂ[X] := C (link p q) * X ^ cost q

lemma letter_list : (univ : Finset Letter) = {(0,0),(0,1),(1,0),(1,1)} := by decide

lemma one_site (p : Letter) :
    ∑ q, term p q = (1 + 3*X)^(1 - cost p) * (1-X)^cost p := by
  obtain ⟨a,b⟩ := p
  have e : (0 : Letter) = (0,0) := rfl
  rw [letter_list]
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [term, link, cost, e, bit_add] <;> ring

variable {ι J : Type} [Fintype ι]

def weight (p : Word ι) := ∑ i, cost (p i)
def sigma (p q : Word ι) := ∏ i, link (p i) (q i)

lemma wt_le (p : Word ι) : weight p ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ _i : ι, 1 := by
      apply sum_le_sum
      intro i _
      unfold cost
      split <;> decide
    _ = _ := by simp

lemma weight_zero (p : Word ι) : weight p = 0 ↔ p = 0 := by
  simp [weight, cost, funext_iff]

def K (n w j : ℕ) : ℂ := (((1 + 3*X)^(n-w) * (1-X)^w : ℂ[X])).coeff j

lemma weight_sum [DecidableEq ι] (p : Word ι) (j : ℕ) :
    ∑ q : Word ι, (if weight q = j then sigma p q else 0) = K (Fintype.card ι) (weight p) j := by
  have e : (∏ i, ∑ q, term (p i) q) =
      (1+3*X)^(Fintype.card ι - weight p) * (1-X)^weight p := by
    simp_rw [one_site, prod_mul_distrib, prod_pow_eq_pow_sum]
    have h : ∑ i, (1 - cost (p i)) = Fintype.card ι - weight p := by
      have hh : (∑ i, (1 - cost (p i))) + weight p = Fintype.card ι := by
        unfold weight
        rw [← sum_add_distrib]
        have e (i : ι) : 1 - cost (p i) + cost (p i) = 1 := by
          unfold cost
          split <;> decide
        simp [e]
      exact Nat.eq_sub_of_add_eq hh
    rw [h]; rfl
  unfold K
  rw [← e, Fintype.prod_sum, finsetSum_coeff]
  apply Fintype.sum_congr
  intro q
  simp only [term, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul, coeff_X_pow]
  unfold weight sigma
  split <;> simp_all only [eq_comm, if_true, if_false, mul_one, mul_zero]

def pack (a b : Bits ι) : Word ι := fun i => (a i,b i)

def pairs : (Bits ι × Bits ι) ≃ Word ι where
  toFun p := pack p.1 p.2
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma sigma_pack (a b u v : Bits ι) :
    sigma (pack a b) (pack u v) = ch v a * ch b u := by
  rw [ch_symm v a]
  simp only [sigma,link,pack,sgn_add,prod_mul_distrib,ch]

def delta (s : Bool) (p : Word ι) : ℂ := if s then (-1)^weight p else 1

lemma delta_pack (s : Bool) (a b : Bits ι) :
    delta s (pack a b) = ch (twist s 1) a * ch b (twist s 1) * ch b (twist s a) := by
  cases s
  · simp [delta, twist]
  · have sole (i j : Bit) : (-1:ℂ)^cost (i,j) = sgn i * sgn j * sgn (j*i) := by
      have e : (0 : Letter) = (0,0) := rfl
      rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
        simp [cost,e]
    simp only [delta, if_true, weight, ← prod_pow_eq_pow_sum, pack, sole,
      prod_mul_distrib, ch, twist, Pi.one_apply, one_mul, mul_one]
end TenLevel

/- Nonnegative Pauli and shadow enumerators for a binary marginal. -/
namespace TenLevel
open Finset
open scoped BigOperators ComplexConjugate

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

def amplitude (ψ : Bits ι → J → ℂ) (p : Word ι) :=
  moment ψ (fun i => (p i).1) (fun i => (p i).2)

def mass (ψ : Bits ι → J → ℂ) (p : Word ι) : ℂ :=
  ↑(Complex.normSq (amplitude ψ p))

def fourier (ψ : Bits ι → J → ℂ) (s : Bool) (q : Word ι) :=
  ∑ p, sigma p q * delta s p * mass ψ p

def cross (ψ : Bits ι → J → ℂ) (s : Bool) (u v : Bits ι) : ℝ :=
  ∑ t, ∑ r, Complex.normSq (∑ y, ch v y * (ψ y t * partner s ψ u y r))

theorem fourier_pack (ψ : Bits ι → J → ℂ) (s : Bool) (u v : Bits ι) :
    fourier ψ s (pack u v) =
      (Fintype.card (Bits ι) : ℂ) *
        (cross ψ s (u+twist s 1) (v+twist s 1) : ℂ) := by
  unfold fourier cross
  simp only [Complex.ofReal_sum]
  rw [← transform_square]
  rw [← Equiv.sum_comp pairs, Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro b
  change sigma (pack a b) _ * delta s (pack a b) * (Complex.normSq (moment ψ a b) : ℂ) = _
  rw [sigma_pack, delta_pack, add_ch v, ch_add b, ch_add b]
  ring

theorem fourier_nonneg (ψ : Bits ι → J → ℂ) (s : Bool) (q : Word ι) :
    0 ≤ (fourier ψ s q).re := by
  obtain ⟨⟨u,v⟩, rfl⟩ := pairs.surjective q
  change 0 ≤ (fourier ψ s (pack u v)).re
  rw [fourier_pack, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _)

def purity (ψ : Bits ι → J → ℂ) : ℝ :=
  ∑ t, ∑ r, Complex.normSq (∑ x, ψ x t * conj (ψ x r))

theorem parseval (ψ : Bits ι → J → ℂ) :
    ∑ p, mass ψ p = (Fintype.card (Bits ι) : ℂ) * (purity ψ : ℂ) := by
  have hh (p : Word ι) : sigma p (pack 0 0) = 1 := by simp [sigma,link,pack]
  simpa only [fourier, hh, delta, Bool.false_eq_true, if_false, mul_one, one_mul, twist,
    add_zero, cross, zero_ch, partner, purity] using
      fourier_pack ψ false 0 0

def level (ψ : Bits ι → J → ℂ) (s : Bool) (j : ℕ) :=
  ∑ p, K (Fintype.card ι) (weight p) j * delta s p * mass ψ p

theorem level_nonneg (ψ : Bits ι → J → ℂ) (s : Bool) (j : ℕ) :
    0 ≤ (level ψ s j).re := by
  have h : level ψ s j = ∑ q, if weight q = j then fourier ψ s q else 0 := by
    unfold level fourier
    simp_rw [← weight_sum, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply Fintype.sum_congr
    intro q
    split <;> simp [*]
  rw [h, Complex.re_sum]
  apply sum_nonneg
  intro q _
  split
  · apply fourier_nonneg
  · simp
end TenLevel

/- Exact dual certificate for twelve qubits and six uniform sites. -/
namespace TenLevel
open Finset Polynomial
open scoped BigOperators ComplexConjugate

def kernel (a b k : ℕ) := (((1 + 3*X)^a * (1-X)^b : ℂ[X])).coeff k

lemma c_0 (a b : ℕ) : kernel a b 0 = 1 := by
  change constantCoeff (((1+3*X)^a * (1-X)^b) : ℂ[X]) = 1
  have hx : constantCoeff (X : ℂ[X]) = 0 := coeff_X_zero
  simp only [map_mul,map_pow,map_add,map_sub,map_one,hx,mul_zero,add_zero,sub_zero,one_pow,mul_one]

lemma c_left (a b k : ℕ) :
    kernel (a+1) b (k+1) = kernel a b (k+1) + 3 * kernel a b k := by
  let p : ℂ[X] := (1+3*X)^a * (1-X)^b
  have e : (1+3*X)^(a+1)*(1-X)^b = p + C (3 : ℂ) * (p*X) := by
    simp only [p, map_ofNat]; ring
  unfold kernel
  rw [e, coeff_add, coeff_C_mul, coeff_mul_X]

lemma c_right (b k : ℕ) :
    kernel 0 (b+1) (k+1) = kernel 0 b (k+1) - kernel 0 b k := by
  simp only [kernel, pow_zero,one_mul,pow_succ (1-X : ℂ[X]) b,mul_sub,mul_one,
    coeff_sub,coeff_mul_X]

lemma c_end (k : ℕ) : kernel 0 0 (k+1) = 0 := by simp [kernel,coeff_one]

def certificate (i : ℕ) : ℂ :=
  13*K 12 i 1 + 4*K 12 i 2 + K 12 i 3 +
    (-1)^i * (20*K 12 i 0 + 6*K 12 i 1 + 2*K 12 i 2)

set_option maxHeartbeats 2600000 in
theorem cert_valid (i : ℕ) (hi : i=0 ∨ (7 ≤ i ∧ i ≤ 12)) :
    certificate i = if i=0 then (10208:ℂ) else -32 := by
  have h (w j) : K 12 w j = kernel (12-w) w j := rfl
  rcases hi with rfl | ⟨hl,hu⟩
  · norm_num [certificate, h, c_0,c_left,c_right,c_end]
  · interval_cases i <;> norm_num [certificate, h, c_0,c_left,c_right,c_end]

end TenLevel

/- A rank obstruction. The hypotheses here will be supplied by the actual AME definition. -/
namespace TenLevel
open Finset
open scoped BigOperators ComplexConjugate

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

theorem dual_identity (ψ : Bits ι → J → ℂ) (h12 : Fintype.card ι = 12)
    (h0 : amplitude ψ 0 = 1)
    (hlow : ∀ p : Word ι, 1 ≤ weight p → weight p ≤ 6 → amplitude ψ p = 0) :
    13 * level ψ false 1 + 4 * level ψ false 2 + level ψ false 3 +
    20 * level ψ true 0 + 6 * level ψ true 1 + 2 * level ψ true 2 =
    10240 - 32 * (4096 * (purity ψ : ℂ)) := by
  calc
    _ = ∑ p, certificate (weight p) * mass ψ p := by
      unfold level
      simp only [h12, mul_sum, ← sum_add_distrib]
      apply Fintype.sum_congr
      intro p
      simp only [certificate, delta, if_true, Bool.false_eq_true, if_false]
      ring
    _ = ∑ p, ((if p=0 then (10240:ℂ) else 0) - 32 * mass ψ p) := by
      apply Fintype.sum_congr
      intro p
      by_cases hp : p = 0
      · have hw := (weight_zero p).mpr hp
        rw [cert_valid _ (Or.inl hw), if_pos hw, if_pos hp, hp]
        norm_num [mass,h0]
      · have hw := mt (weight_zero p).mp hp
        rw [if_neg hp]
        by_cases hl : weight p ≤ 6
        · have e : mass ψ p = 0 := by simp [mass,hlow p (Nat.one_le_iff_ne_zero.mpr hw) hl]
          simp [e]
        · have hu := wt_le p
          rw [h12] at hu
          rw [cert_valid _ (Or.inr ⟨Nat.lt_of_not_ge hl,hu⟩), if_neg hw]
          ring
    _ = _ := by
      have nc : Fintype.card (Bits ι) = 4096 := by
        simp [Bits, Bit, ZMod.card,h12]
      rw [sum_sub_distrib, ← mul_sum, parseval, nc]
      norm_num

theorem purity_bound (ψ : Bits ι → J → ℂ) (h12 : Fintype.card ι = 12)
    (h0 : amplitude ψ 0 = 1)
    (hlow : ∀ p : Word ι, 1 ≤ weight p → weight p ≤ 6 → amplitude ψ p = 0) :
    purity ψ ≤ 5/64 := by
  have hh := congrArg Complex.re (dual_identity ψ h12 h0 hlow)
  norm_num [Complex.add_re,Complex.mul_re,Complex.sub_re] at hh
  linarith only [hh,level_nonneg ψ false 1,level_nonneg ψ false 2,
    level_nonneg ψ false 3,level_nonneg ψ true 0,level_nonneg ψ true 1,level_nonneg ψ true 2]

end TenLevel

/- Spectral lower bound on the Schmidt rank. -/
namespace TenLevel
open Finset Matrix Unitary
open scoped BigOperators ComplexConjugate Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

lemma trace_sq (G : Matrix J J ℂ) (hG : G.IsHermitian) :
    (G * G).trace = ↑(∑ i, (hG.eigenvalues i)^2) := by
  conv_lhs =>
    rw [hG.spectral_theorem, ← map_mul, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [pow_two]

lemma trace_rank_ineq (G : Matrix J J ℂ) (hG : G.IsHermitian) :
    G.trace.re^2 ≤ G.rank * (G*G).trace.re := by
  classical
  let f := hG.eigenvalues
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset J)
    (fun j => if f j ≠ 0 then (1:ℝ) else 0) f
  have he (j : J) : (if f j ≠ 0 then (1:ℝ) else 0) * f j = f j := by
    split <;> simp_all
  have hu (j : J) : (if f j ≠ 0 then (1:ℝ) else 0)^2 =
      (if f j ≠ 0 then (1:ℝ) else 0) := by split <;> simp
  simp_rw [he,hu] at hc
  rw [sum_boole] at hc
  rw [trace_sq G hG, Complex.ofReal_re, hG.trace_eq_sum_eigenvalues, Complex.re_sum,
    hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have ez (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := rfl
  simp only [ez]
  exact hc

def matrixOf (ψ : Bits ι → J → ℂ) : Matrix (Bits ι) J ℂ := Matrix.of ψ

theorem rank_purity (ψ : Bits ι → J → ℂ) (h0 : amplitude ψ 0 = 1) :
    1 ≤ (matrixOf ψ).rank * purity ψ := by
  let A := (matrixOf ψ)ᵀ
  let G := A * Aᴴ
  have gh : G.IsHermitian := isHermitian_mul_conjTranspose_self _
  have ge (i j : J) : G i j = ∑ x, ψ x i * conj (ψ x j) := by
    simp [G, A, matrixOf, Matrix.mul_apply]
  have gt : G.trace = 1 := by
    rw [trace]
    simp only [diag_apply, ge]
    rw [sum_comm]
    change moment ψ 0 0 = 1 at h0
    simpa [moment,rho] using h0
  have gp : (G*G).trace = (purity ψ : ℂ) := by
    rw [trace]
    simp only [diag_apply, Matrix.mul_apply, purity, Complex.ofReal_sum]
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro j
    have e : G j i = conj (G i j) := by rw [ge, ge]; simp [mul_comm]
    rw [e,Complex.mul_conj,ge]
  have h := trace_rank_ineq G gh
  rw [gt,gp,Complex.one_re, one_pow,Complex.ofReal_re] at h
  have hle : G.rank ≤ (matrixOf ψ).rank := by
    simpa only [A,rank_transpose] using rank_mul_le_left A Aᴴ
  have hp : 0 ≤ purity ψ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hp)

theorem rank_bound (ψ : Bits ι → J → ℂ) (h12 : Fintype.card ι = 12)
    (h0 : amplitude ψ 0 = 1)
    (hlow : ∀ p : Word ι, 1 ≤ weight p → weight p ≤ 6 → amplitude ψ p = 0) :
    13 ≤ (matrixOf ψ).rank := by
  by_contra! h
  have h12' : ((matrixOf ψ).rank : ℝ) ≤ 12 := by
    exact_mod_cast (show (matrixOf ψ).rank ≤ 12 from Nat.le_of_lt_succ h)
  have hc := (rank_purity ψ h0).trans
    (mul_le_mul_of_nonneg_left (purity_bound ψ h12 h0 hlow) (Nat.cast_nonneg _))
  linarith
end TenLevel

/- Partial traces in the exact OpenQuantumProblem35 model. -/
namespace TenLevel
open OpenQuantumProblem35 Finset
open scoped BigOperators ComplexConjugate

abbrev Encoding := Bit × Fin 5 ≃ Fin 10
variable {n m : ℕ}

def join (e : Encoding) (x : Bits (Fin n)) (y : Config n 5) : Config n 10 :=
  fun i => e (x i,y i)

def letters (e : Encoding) (n : ℕ) :
    (Bits (Fin n) × Config n 5) ≃ Config n 10 where
  toFun p := join e p.1 p.2
  invFun z := (fun i => (e.symm (z i)).1, fun i => (e.symm (z i)).2)
  left_inv := by
    intro p
    ext i <;> simp [join]
  right_inv := by
    intro z
    funext i
    simp [join]

def splitState (e : Encoding) (ψ : StateVector n 10) : Bits (Fin n) → Config n 5 → ℂ :=
  fun x y => ψ (join e x y)

def flipAt (e : Encoding) (a : Bit) (w : Fin 10) : Fin 10 :=
  e ((e.symm w).1 + a, (e.symm w).2)

def flipBits (e : Encoding) (a : Bits (Fin n)) (z : Config n 10) : Config n 10 :=
  fun i => flipAt e (a i) (z i)

def tag (e : Encoding) (b : Bits (Fin n)) (z : Config n 10) :=
  ch b (fun i => (e.symm (z i)).1)

@[simp] lemma flipAt_zero (e : Encoding) (w : Fin 10) : flipAt e 0 w = w := by
  simp [flipAt]

lemma flip_eq (e : Encoding) (a : Bits (Fin n)) (z : Config n 10) :
    flipBits e a z = z ↔ a=0 := by
  constructor
  · intro h
    funext i
    have hh := congrArg (fun w => (e.symm w).1) (congrFun h i)
    simpa [flipBits,flipAt] using hh
  · rintro rfl
    ext i
    simp [flipBits]

theorem moment_split (e : Encoding) (ψ : StateVector n 10) (a b : Bits (Fin n)) :
    moment (splitState e ψ) a b =
    ∑ z : Config n 10, tag e b z * (ψ (flipBits e a z) * conj (ψ z)) := by
  rw [← Equiv.sum_comp (letters e n), Fintype.sum_prod_type]
  simp only [moment, rho, mul_sum]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro y
  have he : flipBits e a (join e x y) = join e (x+a) y := by
    funext i
    simp [flipBits, flipAt, join]
  have te : tag e b (join e x y) = ch b x := by simp [tag,join]
  change _ = tag e b (join e x y) * (ψ (flipBits e a (join e x y)) * conj (ψ (join e x y)))
  rw [he, te]
  rfl

theorem tag_sum (e : Encoding) (b : Bits (Fin n)) (hb : b ≠ 0) :
    ∑ z : Config n 10, tag e b z = 0 := by
  rw [← Equiv.sum_comp (letters e n), Fintype.sum_prod_type]
  have he (x : Bits (Fin n)) (y : Config n 5) :
      tag e b (letters e n (x,y)) = ch x b := by
    change tag e b (join e x y) = _
    simp [tag, join, ch_symm b x]
  simp_rw [he]
  rw [sum_comm]
  simp [sum_ch,hb]

def paste (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (x : Config m 10)
    (y : Config (n-m) 10) : Config n 10 := permuteConfig π (combineFirst m hm x y)

def front (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin m) :=
  π.symm (leftIndex hm i)

def back (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin (n-m)) :=
  π.symm (rightIndex hm i)

lemma paste_front (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (x : Config m 10)
    (y : Config (n-m) 10) (i : Fin m) : paste hm π x y (front hm π i) = x i := by
  simp [paste,front,permuteConfig]

lemma paste_back (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (x : Config m 10)
    (y : Config (n-m) 10) (i : Fin (n-m)) : paste hm π x y (back hm π i) = y i := by
  simp [paste,back,permuteConfig]

lemma cut_cases (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (∃ i, front hm π i = j) ∨ (∃ i, back hm π i = j) := by
  by_cases h : (π j).val < m
  · left
    refine ⟨⟨(π j).val,h⟩, ?_⟩
    exact π.symm_apply_apply j
  · right
    refine ⟨⟨(π j).val-m, by omega⟩, ?_⟩
    apply π.injective
    simp [back, rightIndex, Fin.ext_iff]
    omega

def window (hm : m ≤ n) (π : Equiv.Perm (Fin n)) :
    Config m 10 × Config (n-m) 10 ≃ Config n 10 where
  toFun p := paste hm π p.1 p.2
  invFun w := (w ∘ front hm π, w ∘ back hm π)
  left_inv := by
    intro p
    apply Prod.ext <;> funext i <;> simp [paste_front, paste_back]
  right_inv := by
    intro w
    funext j
    rcases cut_cases hm π j with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [paste_front,paste_back]

lemma front_inj (hm : m ≤ n) (π : Equiv.Perm (Fin n)) : Function.Injective (front hm π) := by
  intro i j h
  have hij := congrArg (fun z : Fin n => z.val) (π.symm.injective h)
  exact Fin.ext hij

def fits (hm : m ≤ n) (π : Equiv.Perm (Fin n)) (p : Word (Fin n)) : Prop :=
  ∀ j, p j ≠ 0 → j ∈ Set.range (front hm π)

lemma fits_perm (hm : m ≤ n) (p : Word (Fin n)) (h : weight p ≤ m) :
    ∃ π, fits hm π p := by
  let S := univ.filter (fun j => p j ≠ 0)
  have hc : Fintype.card S ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    have hw : weight p = S.card := by
      simp only [weight,cost,S, ← ite_not (p _ = 0), sum_boole, Nat.cast_id]
    rwa [hw] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val)
    (fun i => leftIndex hm (f i)) Subtype.val_injective
    (by
      intro i j he
      have hh := congrArg (fun z : Fin n => z.val) he
      exact f.injective (Fin.ext hh))
  refine ⟨π, fun j hj => ?_⟩
  let s : S := ⟨j, by simp [S,hj]⟩
  exact ⟨f s, π.symm_apply_eq.mpr (hπ s).symm⟩
end TenLevel

/- Every AME(12,10) would have high Schmidt rank for any shared binary/quinary basis encoding. -/
namespace TenLevel
open OpenQuantumProblem35 Finset
open scoped BigOperators ComplexConjugate

variable {n m : ℕ} {hm : m ≤ n} {π : Equiv.Perm (Fin n)} {a b : Bits (Fin n)}

lemma outside_zero (h : fits hm π (pack a b)) (j : Fin n)
    (hj : j ∉ Set.range (front hm π)) : a j = 0 ∧ b j = 0 := by
  have he : pack a b j = 0 := by_contra fun hh => hj (h j hh)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

lemma tag_paste (e : Encoding) (h : fits hm π (pack a b)) (x : Config m 10)
    (y : Config (n-m) 10) :
    tag e b (paste hm π x y) = tag e (b ∘ front hm π) x := by
  unfold tag ch
  symm
  apply Fintype.prod_of_injective (front hm π) (front_inj hm π)
  · intro j hj
    simp [(outside_zero h j hj).2]
  · intro i
    simp [paste_front]

lemma flip_paste (e : Encoding) (h : fits hm π (pack a b)) (x : Config m 10)
    (y : Config (n-m) 10) :
    flipBits e a (paste hm π x y) = paste hm π (flipBits e (a ∘ front hm π) x) y := by
  funext j
  rcases cut_cases hm π j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp [flipBits,paste_front]
  · have hb : back hm π i ∉ Set.range (front hm π) := by
      rintro ⟨k,hk⟩
      have hh := congrArg (fun z : Fin n => z.val) (π.symm.injective hk)
      change k.val = m + i.val at hh
      omega
    simp [flipBits,paste_back,(outside_zero h _ hb).1]

lemma compress (e : Encoding) (ψ : StateVector n 10)
    (hψ : HasMaximallyMixedFirstReduction m hm (permuteState π ψ))
    (h : fits hm π (pack a b)) :
    moment (splitState e ψ) a b =
      ∑ x : Config m 10, tag e (b ∘ front hm π) x *
        (if (a ∘ front hm π) = 0 then ((Fintype.card (Config m 10) : ℂ)⁻¹) else 0) := by
  rw [moment_split, ← Equiv.sum_comp (window hm π), Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro x
  change (∑ y, tag e b (paste hm π x y) *
      (ψ (flipBits e a (paste hm π x y)) * conj (ψ (paste hm π x y)))) = _
  simp_rw [tag_paste e h,flip_paste e h]
  rw [← mul_sum]
  congr 1
  let z := flipBits e (a ∘ front hm π) x
  change reducedDensityFirst m hm (permuteState π ψ) z x = _
  unfold HasMaximallyMixedFirstReduction at hψ
  rw [hψ,maximallyMixed_apply]
  exact if_congr (flip_eq e (a ∘ front hm π) x) rfl rfl

theorem low_moments (e : Encoding) (ψ : StateVector n 10) (hψ : IsAME ψ)
    (p : Word (Fin n)) (hw : weight p ≤ n/2) :
    amplitude (splitState e ψ) p = if p=0 then 1 else 0 := by
  let hm := Nat.div_le_self n 2
  obtain ⟨π,hπ⟩ := fits_perm hm p hw
  obtain ⟨⟨a,b⟩,hp⟩ := pairs.surjective p
  change pack a b = p at hp
  subst p
  change moment (splitState e ψ) a b = _
  rw [compress e ψ (hψ.2 π) hπ]
  by_cases hz : pack a b = 0
  · have ha : a = 0 := funext fun i => congrArg (fun p : Word (Fin n) => (p i).1) hz
    have hb : b = 0 := funext fun i => congrArg (fun p : Word (Fin n) => (p i).2) hz
    rw [if_pos hz,ha,hb]
    have hcomp : (0 : Bits (Fin n)) ∘ front hm π = 0 := rfl
    simp only [hcomp,tag,zero_ch,if_true,one_mul,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by simp)
  · rw [if_neg hz]
    by_cases ha : a ∘ front hm π = 0
    · have hb : b ∘ front hm π ≠ 0 := by
        intro hb
        apply hz
        funext j
        by_cases hj : j ∈ Set.range (front hm π)
        · obtain ⟨i,rfl⟩ := hj
          exact Prod.ext (congrFun ha i) (congrFun hb i)
        · exact Prod.ext (outside_zero hπ _ hj).1 (outside_zero hπ _ hj).2
      rw [← sum_mul, tag_sum e _ hb, zero_mul]
    · simp [ha]

/-- A necessary condition, not an assertion of existence or nonexistence. -/
theorem ame_12_10_restriction (e : Encoding) (ψ : StateVector 12 10) (hψ : IsAME ψ) :
    purity (splitState e ψ) ≤ 5/64 ∧ 13 ≤ (matrixOf (splitState e ψ)).rank := by
  have h0 : amplitude (splitState e ψ) 0 = 1 := by
    have hw := (weight_zero (0 : Word (Fin 12))).mpr rfl
    rw [low_moments e ψ hψ _ (by rw [hw]; exact Nat.zero_le _),if_pos rfl]
  have hl (p : Word (Fin 12)) (hp : 1 ≤ weight p) (hu : weight p ≤ 6) :
      amplitude (splitState e ψ) p = 0 := by
    rw [low_moments e ψ hψ _ hu, if_neg]
    exact fun h => (Nat.one_le_iff_ne_zero.mp hp) ((weight_zero p).mpr h)
  exact ⟨purity_bound _ (Fintype.card_fin 12) h0 hl,
    rank_bound _ (Fintype.card_fin 12) h0 hl⟩

end TenLevel

namespace TenLevel
open OpenQuantumProblem35

/-- All product expansions across the binary/quinary split need at least thirteen terms.
No orthogonality or equal coefficients are assumed. -/
theorem ame_12_10_branch_bound (e : Encoding) (ψ : StateVector 12 10) (hψ : IsAME ψ)
    {r : ℕ} (f : Fin r → Bits (Fin 12) → ℂ) (g : Fin r → Config 12 5 → ℂ)
    (hexp : ∀ x y, splitState e ψ x y = ∑ t, f t x * g t y) : 13 ≤ r := by
  let A : Matrix (Bits (Fin 12)) (Fin r) ℂ := Matrix.of fun x t => f t x
  let B : Matrix (Fin r) (Config 12 5) ℂ := Matrix.of g
  have he : matrixOf (splitState e ψ) = A * B := by
    ext x y
    exact hexp x y
  have hl := (ame_12_10_restriction e ψ hψ).2
  rw [he] at hl
  have hu := (hl.trans (Matrix.rank_mul_le_left A B)).trans (Matrix.rank_le_card_width A)
  simpa only [Fintype.card_fin] using hu

end TenLevel
#print axioms TenLevel.ame_12_10_restriction
#print axioms TenLevel.ame_12_10_branch_bound
