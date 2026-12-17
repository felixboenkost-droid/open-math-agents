import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! No projector with uniform one-bit partial traces on seven binary sites in characteristic 5.
The proof is algebraic and does not use a positive inner product. -/
namespace OddCut
open Finset
abbrev Site := Fin 7
abbrev Conf := Site → Bool
def invert (x : Conf) : Conf := fun i => !(x i)
def toggle (x : Conf) (i : Site) : Conf := Function.update x i (!(x i))
def mirror (s : Finset Site) (x y : Conf) : Conf := fun i => if i ∈ s then !(y i) else x i

lemma invert_injective : Function.Injective invert := by
  intro x y he
  funext i
  have hh := congrFun he i
  simpa [invert] using hh

def mirrorEquiv : Conf ≃ Conf where
  toFun := invert
  invFun := invert
  left_inv x := by funext i; simp [invert]
  right_inv x := by funext i; simp [invert]

variable {K : Type} [Field K]
def fac (K : Type) [Field K] (x y : Conf) (i : Site) : K := if x i = y i then -1 else 1
def parity (K : Type) [Field K] (x y : Conf) := ∏ i, fac K x y i

lemma parity_diag (x : Conf) : parity K x x = -1 := by
  simp [parity,fac,Site]; ring

lemma parity_mult (x y z : Conf) : parity K x z * parity K z y = -parity K x y := by
  have h (i : Site) : fac K x z i * fac K z y i = -1 * fac K x y i := by
    unfold fac
    cases x i <;> cases y i <;> cases z i <;> simp
  unfold parity
  rw [← prod_mul_distrib]
  simp_rw [h]
  rw [prod_mul_distrib]
  simp [Site]; ring

lemma parity_ne (x y : Conf) : parity K x y ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold fac
  split <;> simp

def traceless (Q : Matrix Conf Conf K) :=
  ∀ (i : Site) (x y : Conf), x i = y i → Q (toggle x i) (toggle y i) = - Q x y

lemma mirror_insert (s : Finset Site) (i : Site) (hi : i ∉ s) (x y : Conf) :
    mirror (insert i s) x y =
      if x i = y i then toggle (mirror s x y) i else mirror s x y := by
  funext j
  by_cases he : j=i
  · subst j
    split <;> simp [mirror,toggle,hi] <;> cases h : x i <;> cases k : y i <;> simp_all
  · split <;> simp [toggle,mirror,he]

lemma reflect {Q : Matrix Conf Conf K} (h : traceless Q) (x y : Conf) :
    Q (invert y) (invert x) = parity K x y * Q x y := by
  have ht (s : Finset Site) : Q (mirror s x y) (mirror s y x) =
      (∏ i ∈ s, fac K x y i) * Q x y := by
    induction s using Finset.induction_on with
    | empty =>
      have hm (x y : Conf) : mirror ∅ x y = x := by funext i; simp [mirror]
      simp only [hm, prod_empty, one_mul]
    | @insert i s hi ih =>
      rw [mirror_insert s i hi, mirror_insert s i hi, prod_insert hi]
      by_cases he : x i = y i
      · have hy : mirror s x y i = mirror s y x i := by simp [mirror,hi,he]
        rw [if_pos he, if_pos he.symm, h i _ _ hy, ih]
        simp [fac,he]
      · rw [if_neg he, if_neg (Ne.symm he), ih]
        simp [fac,he]
  have hu (x y : Conf) : mirror univ x y = invert y := by funext i; simp [mirror,invert]
  simpa only [hu,parity] using ht univ

lemma reflect_square {Q : Matrix Conf Conf K} (h : traceless Q) (x y : Conf) :
    (Q * Q) (invert y) (invert x) = -parity K x y * (Q * Q) x y := by
  simp only [Matrix.mul_apply, mul_sum]
  refine Fintype.sum_equiv mirrorEquiv.symm _ _ ?_
  intro z
  change _ = -parity K x y * (Q x (invert z) * Q (invert z) y)
  have he : invert (invert z) = z := mirrorEquiv.left_inv z
  have h1 := reflect h (invert z) y
  have h2 := reflect h x (invert z)
  rw [he] at h1 h2
  rw [h1,h2, ← parity_mult x y (invert z)]
  ring
lemma no_full_square (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (Q : Matrix Conf Conf K) (h : traceless Q)
    (hs : ∀ x y, (Q * Q) x y = 2 * Q x y + 3 * (if x=y then 1 else 0)) : False := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have hz (x y : Conf) : Q x y = 0 := by
    have hh := reflect_square h x y
    rw [hs,hs,reflect h] at hh
    by_cases he : x=y
    · subst y
      rw [if_pos rfl,if_pos rfl,parity_diag] at hh
      apply mul_left_cancel₀ h4
      linear_combination -hh
    · rw [if_neg he, if_neg (fun h => he (invert_injective h).symm)] at hh
      apply mul_left_cancel₀ (mul_ne_zero h4 (parity_ne x y))
      linear_combination hh
  have h0 := hs (fun _ => false) (fun _ => false)
  simp [Matrix.mul_apply,hz] at h0
  exact h3 h0.symm

/-- A rank-independent obstruction over any field in which 2 and 3 are nonzero. -/
theorem no_seven_projector (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (P : Matrix Conf Conf K) (hp : P * P = P)
    (ht : ∀ (i : Site) (x y : Conf), x i = y i →
      2 * (P x y + P (toggle x i) (toggle y i)) = if x=y then 1 else 0) :
    False := by
  let Q : Matrix Conf Conf K := (4:K) • P - 1
  have he (x y) : Q x y = 4 * P x y - if x=y then 1 else 0 := by
    simp [Q, Matrix.one_apply]
  apply no_full_square h2 h3 Q
  · intro i x y hxy
    have hh : toggle x i = toggle y i ↔ x=y := by
      constructor
      · intro h
        funext j
        by_cases hj : j=i
        · exact hj.symm ▸ hxy
        · simpa [toggle,hj] using congrFun h j
      · intro h; rw [h]
    rw [he,he,if_congr hh rfl rfl]
    linear_combination 2 * ht i x y hxy
  · have eq : Q * Q = (8:K) • P + 1 := by
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hp]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    intro x y
    rw [eq,he]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    ring

/-- The two vectors can be unrelated. No conjugation on the field is needed. -/
theorem no_dual_pair {J : Type} [Fintype J] [DecidableEq J]
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (U : Matrix Conf J K) (V : Matrix J Conf K)
    (h5 : (32 : K) • (V * U) = 1)
    (h6 : ∀ (i : Site) (x y : Conf), x i = y i →
      64 * ((U * V) x y + (U * V) (toggle x i) (toggle y i)) = if x=y then 1 else 0) :
    False := by
  apply no_seven_projector h2 h3 ((32 : K) • (U * V))
  · calc
      _ = (32 : K) • (U * ((32 : K) • (V * U)) * V) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by rw [h5, Matrix.mul_one]
  · intro i x y hxy
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination h6 i x y hxy

#print axioms no_dual_pair
end OddCut
