import Mathlib.Data.Nat.Basic

/-! Finite System F type syntax. The natural scope parameter counts available
outer type-variable positions, independently of native universe levels. -/
namespace Lemmatheca.TypeTheory.SystemF

inductive Ty where
  | var : Nat → Ty
  | arr : Ty → Ty → Ty
  | all : Ty → Ty
  deriving DecidableEq, Repr

/-- Scope uses newest-first type indices; only a universal introduces a position. -/
def Scoped : Nat → Ty → Prop
  | n, .var i => i < n
  | n, .arr A B => Scoped n A ∧ Scoped n B
  | n, .all A => Scoped (n + 1) A

def Closed (A : Ty) : Prop := Scoped 0 A

namespace Ty

def size : Ty → Nat
  | .var _ => 1
  | .arr A B => 1 + size A + size B
  | .all A => 1 + size A

/-- The least length of an outer prefix supplying all free type positions. -/
def scopeBound : Ty → Nat
  | .var i => i + 1
  | .arr A B => max (scopeBound A) (scopeBound B)
  | .all A => (scopeBound A).pred

theorem size_pos (A : Ty) : 0 < A.size := by
  cases A <;> simp only [size] <;> omega

theorem size_lt_arr_left (A B : Ty) : A.size < (arr A B).size := by
  simp only [size]
  omega

theorem size_lt_arr_right (A B : Ty) : B.size < (arr A B).size := by
  simp only [size]
  omega

theorem size_lt_all (A : Ty) : A.size < (all A).size := by
  simp only [size]
  omega

theorem ne_arr_left (A B : Ty) : A ≠ arr A B := by
  intro h
  have hs := congrArg size h
  simp only [size] at hs
  omega

theorem ne_arr_right (A B : Ty) : B ≠ arr A B := by
  intro h
  have hs := congrArg size h
  simp only [size] at hs
  omega

theorem ne_all_self (A : Ty) : A ≠ all A := by
  intro h
  have hs := congrArg size h
  simp only [size] at hs
  omega

theorem var_ne_arr (i : Nat) (A B : Ty) : var i ≠ arr A B := by
  intro h
  cases h

theorem var_ne_all (i : Nat) (A : Ty) : var i ≠ all A := by
  intro h
  cases h

theorem arr_ne_all (A B C : Ty) : arr A B ≠ all C := by
  intro h
  cases h

end Ty

namespace Scoped

theorem mono {n m : Nat} {A : Ty} (h : Scoped n A) (hnm : n ≤ m) :
    Scoped m A := by
  induction A generalizing n m with
  | var i => exact Nat.lt_of_lt_of_le h hnm
  | arr A B ihA ihB => exact ⟨ihA h.1 hnm, ihB h.2 hnm⟩
  | all A ih => exact ih h (Nat.add_le_add_right hnm 1)

theorem iff_scopeBound_le (n : Nat) (A : Ty) :
    Scoped n A ↔ A.scopeBound ≤ n := by
  induction A generalizing n with
  | var i => exact Nat.lt_iff_add_one_le
  | arr A B ihA ihB => simp only [Scoped, Ty.scopeBound, ihA, ihB, max_le_iff]
  | all A ih =>
    change Scoped (n + 1) A ↔ A.scopeBound.pred ≤ n
    rw [ih]
    exact Nat.pred_le_iff.symm

theorem at_scopeBound (A : Ty) : Scoped A.scopeBound A := by
  exact (iff_scopeBound_le A.scopeBound A).mpr (Nat.le_refl _)

theorem not_of_lt_scopeBound {n : Nat} {A : Ty} (h : n < A.scopeBound) :
    ¬ Scoped n A := by
  intro hs
  exact Nat.not_le_of_lt h ((iff_scopeBound_le n A).mp hs)

end Scoped

theorem closed_iff_scopeBound_eq_zero (A : Ty) :
    Closed A ↔ A.scopeBound = 0 := by
  rw [Closed, Scoped.iff_scopeBound_le]
  exact Nat.le_zero

/-- A Boolean tree traversal, without a program or typing-derivation output. -/
def scopedTest : Nat → Ty → Bool
  | n, .var i => decide (i < n)
  | n, .arr A B => scopedTest n A && scopedTest n B
  | n, .all A => scopedTest (n + 1) A

/-- The alternative test first computes the one required outer-prefix bound. -/
def scopeBoundTest (n : Nat) (A : Ty) : Bool := decide (A.scopeBound ≤ n)

theorem scopedTest_eq_true (n : Nat) (A : Ty) :
    scopedTest n A = true ↔ Scoped n A := by
  induction A generalizing n with
  | var i => simp only [scopedTest, decide_eq_true_eq, Scoped]
  | arr A B ihA ihB => simp only [scopedTest, Bool.and_eq_true, ihA, ihB, Scoped]
  | all A ih => exact ih (n + 1)

theorem scopeBoundTest_eq_true (n : Nat) (A : Ty) :
    scopeBoundTest n A = true ↔ Scoped n A := by
  simp only [scopeBoundTest, decide_eq_true_eq, Scoped.iff_scopeBound_le]

namespace Examples

def B : Ty := .all (.arr (.var 0) (.arr (.var 0) (.var 0)))

theorem B_closed : Closed B := by
  simp [Closed, Scoped, B]

end Examples

end Lemmatheca.TypeTheory.SystemF
