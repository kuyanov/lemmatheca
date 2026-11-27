import Lemmatheca.DependentFunctionTypes.Basic
import Mathlib.Data.Fin.Basic

namespace Lemmatheca.Entry.DependentFunctionTypes

open Lemmatheca.TypeTheory.DependentFunctions

def zeroSection (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

theorem small_fiber_values (k : Nat) :
    ((∃ i : Fin 1, i.val = k) ↔ k = 0) ∧
    ((∃ i : Fin 2, i.val = k) ↔ k = 0 ∨ k = 1) ∧
    ((∃ i : Fin 3, i.val = k) ↔ k = 0 ∨ k = 1 ∨ k = 2) := by
  have values (m : Nat) : (∃ i : Fin m, i.val = k) ↔ k < m := by
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hk
      exact ⟨⟨k, hk⟩, rfl⟩
  have belowOne : k < 1 ↔ k = 0 := by
    constructor
    · intro hk
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    · intro hk
      exact hk ▸ Nat.zero_lt_one
  have stepTwo : k < 2 ↔ k < 1 ∨ k = 1 := Nat.lt_succ_iff_lt_or_eq
  have belowTwo : k < 2 ↔ k = 0 ∨ k = 1 :=
    stepTwo.trans (or_congr belowOne Iff.rfl)
  have stepThree : k < 3 ↔ k < 2 ∨ k = 2 := Nat.lt_succ_iff_lt_or_eq
  have belowThree : k < 3 ↔ k = 0 ∨ k = 1 ∨ k = 2 :=
    stepThree.trans ((or_congr belowTwo Iff.rfl).trans or_assoc)
  exact ⟨(values 1).trans belowOne, (values 2).trans belowTwo,
    (values 3).trans belowThree⟩

theorem largest_unique (n : Nat) (j : Fin (n + 1))
    (hj : ∀ i : Fin (n + 1), i.val ≤ j.val) : j = Fin.last n := by
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (hj (Fin.last n))

theorem no_unshifted_section (t : (n : Nat) → Fin n) : False := by
  exact Fin.elim0 (t 0)

theorem zeroSection_val (n : Nat) : (zeroSection n).val = 0 := by
  rfl

theorem zeroSection_ne_largest_at_one : zeroSection 1 ≠ Fin.last 1 := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

theorem zeroSection_ne_largest : zeroSection ≠ Fin.last := by
  intro h
  exact zeroSection_ne_largest_at_one (congrFun h 1)

theorem no_universal_element (p : (A : Type) → A) : False := by
  exact Fin.elim0 (p (Fin 0))

end Lemmatheca.Entry.DependentFunctionTypes
