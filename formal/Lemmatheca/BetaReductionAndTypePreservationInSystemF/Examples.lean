import Lemmatheca.BetaReductionAndTypePreservationInSystemF.Basic
import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Examples

namespace Lemmatheca.Entry.BetaReductionAndTypePreservationInSystemF

open Lemmatheca.TypeTheory.SystemF
open Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping (polyId)

theorem identity_application_reduce (U : Ty) (a : Raw) :
    Relation.ReflTransGen Beta (.app (.typeApp polyId U) a) a := by
  have first : Beta (.app (.typeApp polyId U) a) (.app (.lam U (.var 0)) a) :=
    Beta.appL Beta.typeBeta
  have second : Beta (.app (.lam U (.var 0)) a) a := Beta.termBeta
  exact (Relation.ReflTransGen.single first).tail second

def nested : Raw :=
  .typeLam (.lam (.var 0) (.app (.typeApp polyId (.var 0)) (.var 0)))

def nestedMiddle : Raw :=
  .typeLam (.lam (.var 0) (.app (.lam (.var 0) (.var 0)) (.var 0)))

theorem nested_typed : HasType 0 [] nested Examples.I := by
  apply HasType.typeLam
  apply HasType.lam (by change 0 < 1; decide)
  exact HasType.app
    (Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_instance
      (by simp [WF, Scoped]) (by change 0 < 1; decide))
    (HasType.var (by simp [WF, Scoped]) rfl)

theorem nested_step : Beta nested nestedMiddle := by
  exact Beta.typeLam (Beta.lam (Beta.appL Beta.typeBeta))

theorem nestedMiddle_step : Beta nestedMiddle polyId := by
  exact Beta.typeLam (Beta.lam Beta.termBeta)

theorem unweakened_opening_not_typed :
    ¬ HasType 1 [.var 0] (Raw.typeSubst0 (.var 0) Examples.I)
      (Ty.subst0 (.var 0) Examples.I) := by
  intro h
  have hl := ((HasType.var_iff 1 [.var 0] 0 Examples.I).mp h).2
  have hI : Ty.var 0 = Examples.I := Option.some.inj hl
  exact Ty.var_ne_all 0 (.arr (.var 0) (.var 0)) hI

theorem actual_freshness_redex_typed :
    HasType 1 [.var 0] (.typeApp (.typeLam (.var 0)) Examples.I) (.var 0) := by
  exact HasType.typeApp
    Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.ambient_abstraction_typed
    (Examples.I_closed.mono (by decide))

def weakStopped : Raw :=
  .lam (.var 0) (.app (.lam (.var 0) (.var 0)) (.var 0))

theorem weakStopped_typed :
    HasType 1 [] weakStopped (.arr (.var 0) (.var 0)) := by
  apply HasType.lam (by change 0 < 1; decide)
  exact HasType.app
    (HasType.lam (by change 0 < 1; decide) (HasType.var (by simp [WF, Scoped]) rfl))
    (HasType.var (by simp [WF, Scoped]) rfl)

theorem weakStopped_step :
    Beta weakStopped (.lam (.var 0) (.var 0)) := by
  exact Beta.lam Beta.termBeta

def expansion : Raw := .app (.lam Examples.I polyId) (.var 0)

theorem expansion_not_scoped : ¬ RawScoped 0 0 expansion := by
  intro h
  exact Nat.lt_irrefl 0 h.2

end Lemmatheca.Entry.BetaReductionAndTypePreservationInSystemF
