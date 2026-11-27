import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Basic
import Lemmatheca.SystemFTypesAndTypeVariableScope.Examples

namespace Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping

open Lemmatheca.TypeTheory.SystemF

/-- One literal term, with its type abstraction present in the syntax. -/
def polyId : Raw := .typeLam (.lam (.var 0) (.var 0))

theorem polyId_typed {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    HasType n Γ polyId Examples.I := by
  have hv : Scoped (n + 1) (Ty.var 0) := by
    change 0 < n + 1
    omega
  exact HasType.typeLam (HasType.lam hv
    (HasType.var ⟨hv, (WF.weaken_iff n Γ).mpr hΓ⟩ rfl))

theorem polyId_rawScoped : RawScoped 0 0 polyId := by
  exact (polyId_typed (n := 0) (Γ := []) trivial).toRawScoped

theorem polyId_instance {n : Nat} {Γ : Ctx} {U : Ty}
    (hΓ : WF n Γ) (hU : Scoped n U) :
    HasType n Γ (.typeApp polyId U) (.arr U U) := by
  have h := HasType.typeApp (polyId_typed hΓ) hU
  simpa only [Examples.I, Ty.subst0, Ty.subst, Ty.singleSub] using h

theorem open_instance :
    HasType 1 [] (.typeApp polyId (.var 0)) (.arr (.var 0) (.var 0)) := by
  exact polyId_instance trivial (by change 0 < 1; decide)

theorem universal_instance :
    HasType 0 [] (.typeApp polyId Examples.I) (.arr Examples.I Examples.I) := by
  exact polyId_instance trivial Examples.I_closed

theorem universal_instance_application :
    HasType 0 [] (.app (.typeApp polyId Examples.I) polyId) Examples.I := by
  exact HasType.app universal_instance (polyId_typed trivial)

def interleaved : Raw := .typeLam (.lam (.var 0) (.typeLam (.lam (.var 0) (.var 1))))

theorem interleaved_typed :
    HasType 0 [] interleaved (.all (.arr (.var 0) (.all (.arr (.var 0) (.var 1))))) := by
  apply HasType.typeLam
  apply HasType.lam (by change 0 < 1; decide)
  apply HasType.typeLam
  apply HasType.lam (by change 0 < 2; decide)
  exact HasType.var (by simp [WF, Scoped, Ty.weaken, Ty.rename]) rfl

theorem interleaved_rawScoped : RawScoped 0 0 interleaved := by
  exact interleaved_typed.toRawScoped

theorem weakened_single_context :
    ([Ty.var 0].map Ty.weaken) = [Ty.var 1] := by
  rfl

theorem ambient_abstraction_typed :
    HasType 1 [.var 0] (.typeLam (.var 0)) (.all (.var 1)) := by
  apply HasType.typeLam
  exact HasType.var (by simp [WF, Scoped, Ty.weaken, Ty.rename]) rfl

theorem ambient_abstraction_not_generalized :
    ¬ HasType 1 [.var 0] (.typeLam (.var 0)) (.all (.var 0)) := by
  intro h
  obtain ⟨A, hA, ht⟩ := (HasType.typeLam_iff 1 [.var 0] (.var 0) (.all (.var 0))).mp h
  have hA' : A = .var 0 := (Ty.all.inj hA).symm
  subst A
  have hl := ((HasType.var_iff _ _ _ _).mp ht).2
  simp [Ty.weaken, Ty.rename] at hl

/-- This genuine premise would make the proposed unweakened rule fail. -/
theorem unweakened_premise_typed :
    HasType 2 [.var 0] (.var 0) (.var 0) := by
  exact HasType.var (by simp [WF, Scoped]) rfl

def ignoredArgumentHead : Raw := .typeLam polyId

theorem ignoredArgumentHead_typed :
    HasType 0 [] ignoredArgumentHead (.all Examples.I) := by
  exact HasType.typeLam (polyId_typed trivial)

theorem ignored_argument_untypable (A : Ty) :
    ¬ HasType 0 [] (.typeApp ignoredArgumentHead (.var 0)) A := by
  intro h
  have hs := ((HasType.typeApp_iff 0 [] ignoredArgumentHead (.var 0) A).mp h).1
  exact Nat.lt_irrefl 0 hs

theorem ignored_argument_not_rawScoped :
    ¬ RawScoped 0 0 (.typeApp ignoredArgumentHead (.var 0)) := by
  intro h
  exact Nat.lt_irrefl 0 h.2

def badUnusedContext : Ctx := [Examples.I, .var 0]

def badTargetContext : Ctx := [.var 0]

theorem badUnusedContext_lookup : badUnusedContext[0]? = some Examples.I := by
  rfl

theorem badUnusedContext_not_wf : ¬ WF 0 badUnusedContext := by
  simp [badUnusedContext, WF, Scoped]

theorem badUnusedContext_var_untypable :
    ¬ HasType 0 badUnusedContext (.var 0) Examples.I := by
  intro h
  exact badUnusedContext_not_wf ((HasType.var_iff _ _ _ _).mp h).1

theorem badTargetContext_not_wf : ¬ WF 0 badTargetContext := by
  simp [badTargetContext, WF, Scoped]

theorem badTargetContext_identity_untypable (A : Ty) :
    ¬ HasType 0 badTargetContext polyId A := by
  intro h
  exact badTargetContext_not_wf h.contextWF

end Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping
