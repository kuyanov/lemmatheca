import Lemmatheca.TypeRenamingAndWeakeningInSystemF.Basic
import Lemmatheca.SystemFTypesAndTypeVariableScope.Examples

namespace Lemmatheca.TypeTheory.SystemF.RenamingExamples

open STLC (liftRen swap01)

theorem lifted_shift_third : liftRen Nat.succ 2 = 3 := by
  rfl

theorem weaken_open_universal :
    Ty.weaken Examples.O = .all (.arr (.var 0) (.var 2)) := by
  rfl

def exchangeType : Ty := .all (.arr (.var 0) (.arr (.var 1) (.var 2)))

theorem exchangeType_scoped : Scoped 2 exchangeType := by
  simp [Scoped, exchangeType]

theorem exchangeType_renamed :
    Ty.rename swap01 exchangeType =
      .all (.arr (.var 0) (.arr (.var 2) (.var 1))) := by
  rfl

theorem unlifted_successor_body :
    Ty.all (Ty.rename Nat.succ (.arr (.var 0) (.var 1))) =
      .all (.arr (.var 1) (.var 2)) := by
  rfl

theorem unlifted_successor_ne :
    Ty.weaken Examples.O ≠
      .all (Ty.rename Nat.succ (.arr (.var 0) (.var 1))) := by
  decide

def collapse : STLC.Ren := fun _ => 0

theorem collapse_not_injective : ¬ Function.Injective collapse := by
  intro h
  exact Nat.zero_ne_one (h (show collapse 0 = collapse 1 from rfl))

theorem collapse_bounded : Ty.Bounded 1 1 collapse := by
  intro i _hi
  exact Nat.zero_lt_succ 0

theorem rename_collapse_open : Ty.rename collapse Examples.O = Examples.O := by
  rfl

theorem unlifted_collapse_body :
    Ty.all (Ty.rename collapse (.arr (.var 0) (.var 1))) = Examples.I := by
  rfl

theorem unlifted_collapse_ne :
    Ty.rename collapse Examples.O ≠
      .all (Ty.rename collapse (.arr (.var 0) (.var 1))) := by
  decide

def skipAfterZero : STLC.Ren
  | 0 => 0
  | i + 1 => i + 2

theorem skipAfterZero_ne_id : skipAfterZero ≠ id := by
  intro h
  have hh := congrFun h 1
  exact (by decide : (2 : Nat) ≠ 1) hh

theorem rename_skipAfterZero_open :
    Ty.rename skipAfterZero Examples.O = Examples.O := by
  rfl

theorem rename_skipAfterZero_var_one :
    Ty.rename skipAfterZero (.var 1) = .var 2 := by
  rfl

theorem var_one_not_scoped_one : ¬ Scoped 1 (.var 1) := by
  simp [Scoped]

theorem var_one_scoped_two : Scoped 2 (.var 1) := by
  simp [Scoped]

end Lemmatheca.TypeTheory.SystemF.RenamingExamples
