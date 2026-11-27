import Lemmatheca.CallByValueTypeSafetyForSystemF.Basic
import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Examples

namespace Lemmatheca.Entry.CallByValueTypeSafetyForSystemF

open Lemmatheca.TypeTheory.SystemF
open Lemmatheca.TypeTheory.SystemF.CBV
open Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping (polyId)

/-- The two exact guarded edges of the polymorphic identity computation. -/
theorem identity_evaluation (U : Ty) (a : Raw) (ha : Value a) :
    Step (.app (.typeApp polyId U) a) (.app (.lam U (.var 0)) a) ∧
      Step (.app (.lam U (.var 0)) a) a := by
  exact ⟨Step.appL Step.typeBeta, Step.termBeta ha⟩

def monoId : Raw := .lam Examples.I (.var 0)

def waitingArgument : Raw := .app monoId polyId

def waitingSource : Raw := .app monoId waitingArgument

theorem monoId_typed : HasType 0 [] monoId (.arr Examples.I Examples.I) := by
  exact HasType.lam Examples.I_closed
    (HasType.var ⟨Examples.I_closed, trivial⟩ rfl)

theorem waiting_typed :
    HasType 0 [] waitingArgument Examples.I ∧ HasType 0 [] waitingSource Examples.I := by
  have hr : HasType 0 [] waitingArgument Examples.I :=
    HasType.app monoId_typed
      (Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_typed trivial)
  exact ⟨hr, HasType.app monoId_typed hr⟩

theorem waiting_steps : Step waitingSource waitingArgument ∧
    Step waitingArgument polyId ∧ ¬ Value waitingArgument := by
  have hr : Step waitingArgument polyId := Step.termBeta (Value.typeLam _)
  refine ⟨Step.appR (Value.lam _ _) hr, hr, ?_⟩
  intro hv
  cases hv

def wrongTypeApplication : Raw := .typeApp monoId Examples.I

def wrongTermApplication : Raw := .app polyId polyId

theorem wrongTypeApplication_scoped : RawScoped 0 0 wrongTypeApplication := by
  exact ⟨monoId_typed.toRawScoped, Examples.I_closed⟩

theorem wrongTermApplication_scoped : RawScoped 0 0 wrongTermApplication := by
  exact ⟨Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_rawScoped,
    Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_rawScoped⟩

theorem wrongTypeApplication_stuck : Stuck wrongTypeApplication := by
  constructor
  · intro u h
    cases h with
    | typeApp hhead => exact (Value.lam _ _).no_step _ hhead
  · intro hv
    cases hv

theorem wrongTermApplication_stuck : Stuck wrongTermApplication := by
  constructor
  · intro u h
    cases h with
    | appL hhead => exact (Value.typeLam _).no_step _ hhead
    | appR _ harg => exact (Value.typeLam _).no_step _ harg
  · intro hv
    cases hv

theorem wrongTypeApplication_untypable (A : Ty) :
    ¬ HasType 0 [] wrongTypeApplication A := by
  intro h
  cases h with
  | typeApp hf _ => cases hf

theorem wrongTermApplication_untypable (A : Ty) :
    ¬ HasType 0 [] wrongTermApplication A := by
  intro h
  cases h with
  | app hf _ => cases hf

def weakTermValue : Raw := .lam Examples.I (.app monoId (.var 0))

def weakTypeValue : Raw := .typeLam (.typeApp polyId (.var 0))

theorem weakTermValue_typed :
    HasType 0 [] weakTermValue (.arr Examples.I Examples.I) := by
  exact HasType.lam Examples.I_closed
    (HasType.app
      (HasType.lam Examples.I_closed
        (HasType.var ⟨Examples.I_closed, Examples.I_closed, trivial⟩ rfl))
      (HasType.var ⟨Examples.I_closed, trivial⟩ rfl))

theorem weakTypeValue_typed : HasType 0 [] weakTypeValue Examples.I := by
  exact HasType.typeLam
    (Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_instance trivial
      (by change 0 < 1; decide))

theorem weakTermValue_beta : Beta weakTermValue monoId := by
  exact Beta.lam Beta.termBeta

theorem weakTypeValue_beta : Beta weakTypeValue polyId := by
  exact Beta.typeLam Beta.typeBeta

theorem open_variable : HasType 0 [Examples.I] (.var 0) Examples.I ∧ Stuck (.var 0) := by
  constructor
  · exact HasType.var ⟨Examples.I_closed, trivial⟩ rfl
  · constructor
    · intro u h
      cases h
    · intro hv
      cases hv

end Lemmatheca.Entry.CallByValueTypeSafetyForSystemF
