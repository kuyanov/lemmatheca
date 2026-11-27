import Lemmatheca.TermRenamingAndWeakeningInSystemF.Basic
import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Examples

namespace Lemmatheca.Entry.TermRenamingAndWeakeningInSystemF

open Lemmatheca.TypeTheory.SystemF
open Lemmatheca.TypeTheory.STLC (Ren liftRen swap01)

/-- The exact four-binder tree used for the map calculation and exchange question. -/
def alternating (A B : Ty) (i : Nat) : Raw :=
  .typeLam (.lam A (.typeLam (.lam B (.var i))))

theorem rename_alternating (A B : Ty) (i : Nat) (ρ : Ren) :
    Raw.rename ρ (alternating A B i) =
      alternating A B (liftRen (liftRen ρ) i) := by
  rfl

def q : Raw := alternating (.var 0) (.var 0) 2

def D : Ty := .all (.arr (.var 0) (.all (.arr (.var 0) (.var 2))))

theorem q_typed : HasType 1 [.var 0] q D := by
  apply HasType.typeLam
  apply HasType.lam (by change 0 < 2; decide)
  apply HasType.typeLam
  apply HasType.lam (by change 0 < 3; decide)
  exact HasType.var (by simp [WF, Scoped, Ty.weaken, Ty.rename]) rfl

theorem q_weaken :
    Raw.weaken q = alternating (.var 0) (.var 0) 3 := by
  rfl

theorem q_weaken_typed :
    HasType 1 [.var 0, .var 0] (Raw.weaken q) D := by
  exact q_typed.weaken (by change 0 < 1; decide)

theorem q_rawScoped : RawScoped 1 1 q := by
  exact q_typed.toRawScoped

theorem q_weaken_rawScoped : RawScoped 1 2 (Raw.weaken q) := by
  exact q_rawScoped.weaken

theorem exchange_alternating_zero (A B : Ty) :
    Raw.rename swap01 (alternating A B 0) = alternating A B 0 := by
  rfl

theorem exchange_alternating_one (A B : Ty) :
    Raw.rename swap01 (alternating A B 1) = alternating A B 1 := by
  rfl

theorem exchange_alternating_two (A B : Ty) :
    Raw.rename swap01 (alternating A B 2) = alternating A B 3 := by
  rfl

theorem exchange_alternating_three (A B : Ty) :
    Raw.rename swap01 (alternating A B 3) = alternating A B 2 := by
  rfl

theorem exchange_alternating_four (A B : Ty) :
    Raw.rename swap01 (alternating A B 4) = alternating A B 4 := by
  rfl

theorem weaken_typeLam_var_zero :
    Raw.weaken (.typeLam (.var 0)) = .typeLam (.var 1) := by
  rfl

theorem correctly_weakened_ambient_typed :
    HasType 1 [Examples.I, .var 0] (Raw.weaken (.typeLam (.var 0)))
      (.all (.var 1)) := by
  exact Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.ambient_abstraction_typed.weaken
    (Scoped.mono Examples.I_closed (by decide))

/-- The proposed wrong body uses the lifted successor at a type abstraction. -/
theorem incorrect_typeLam_rename_value :
    Raw.typeLam (Raw.rename (liftRen Nat.succ) (.var 0)) = .typeLam (.var 0) := by
  rfl

theorem incorrectly_weakened_ambient_typed :
    HasType 1 [Examples.I, .var 0] (.typeLam (.var 0)) (.all Examples.I) := by
  apply HasType.typeLam
  exact HasType.var (by simp [WF, Scoped, Examples.I, Ty.weaken, Ty.rename, liftRen]) rfl

theorem incorrectly_weakened_ambient_not_typed :
    ¬ HasType 1 [Examples.I, .var 0] (.typeLam (.var 0)) (.all (.var 1)) := by
  intro h
  have heq : Examples.I = Ty.var 1 :=
    Ty.all.inj (HasType.unique incorrectly_weakened_ambient_typed h)
  cases heq

end Lemmatheca.Entry.TermRenamingAndWeakeningInSystemF
