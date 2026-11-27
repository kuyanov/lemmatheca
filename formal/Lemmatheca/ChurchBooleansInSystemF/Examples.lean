import Lemmatheca.ChurchBooleansInSystemF.Basic

/-! Concrete evaluation-order and unavailable-type examples for Church Booleans. -/
namespace Lemmatheca.Entry.ChurchBooleansInSystemF

open Lemmatheca.TypeTheory.SystemF

def discardedArgument : Raw :=
  .app (.lam Examples.B (.var 0)) Raw.churchFalse

def discardingSelector : Raw :=
  Raw.churchSelect Examples.B Raw.churchTrue Raw.churchTrue discardedArgument

theorem discardingSelector_cbv :
    Relation.ReflTransGen CBV.Step discardingSelector Raw.churchTrue := by
  have hT : CBV.Value Raw.churchTrue := CBV.Value.typeLam _
  have hF : CBV.Value Raw.churchFalse := CBV.Value.typeLam _
  have h₁ : CBV.Step discardingSelector
      (.app (.app (.lam Examples.B (.lam Examples.B (.var 1))) Raw.churchTrue)
        discardedArgument) := CBV.Step.appL (CBV.Step.appL CBV.Step.typeBeta)
  have h₂ : CBV.Step
      (.app (.app (.lam Examples.B (.lam Examples.B (.var 1))) Raw.churchTrue)
        discardedArgument)
      (.app (.lam Examples.B Raw.churchTrue) discardedArgument) :=
    CBV.Step.appL (CBV.Step.termBeta hT)
  have h₃ : CBV.Step (.app (.lam Examples.B Raw.churchTrue) discardedArgument)
      (.app (.lam Examples.B Raw.churchTrue) Raw.churchFalse) :=
    CBV.Step.appR (CBV.Value.lam _ _) (CBV.Step.termBeta hF)
  have h₄ : CBV.Step (.app (.lam Examples.B Raw.churchTrue) Raw.churchFalse)
      Raw.churchTrue := CBV.Step.termBeta hF
  exact (((Relation.ReflTransGen.single h₁).tail h₂).tail h₃).tail h₄

/-- The direct full-beta final edge is unavailable as a weak step. -/
theorem discardingSelector_waits :
    ¬ CBV.Step (.app (.lam Examples.B Raw.churchTrue) discardedArgument)
      Raw.churchTrue := by
  intro h
  cases h with
  | termBeta hv => cases hv

def unscopedSelection : Raw :=
  Raw.churchSelect (.var 0) Raw.churchTrue Raw.churchTrue Raw.churchFalse

theorem unscopedSelection_not_typed (A : Ty) :
    ¬ HasType 0 [] unscopedSelection A := by
  intro h
  obtain ⟨_, hf, _⟩ := (HasType.app_iff _ _ _ _ _).mp h
  obtain ⟨_, hh, _⟩ := (HasType.app_iff _ _ _ _ _).mp hf
  exact Nat.not_lt_zero 0 ((HasType.typeApp_iff _ _ _ _ _).mp hh).1

end Lemmatheca.Entry.ChurchBooleansInSystemF
