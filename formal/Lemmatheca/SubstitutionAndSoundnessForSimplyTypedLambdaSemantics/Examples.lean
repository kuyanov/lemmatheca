import Lemmatheca.SubstitutionAndSoundnessForSimplyTypedLambdaSemantics.Soundness
import Lemmatheca.DenotationalModelsOfSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.SubstitutionAndSoundnessForSimplyTypedLambdaSemantics

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.Implicational
open Lemmatheca.TypeTheory.STLC.Semantics
open Lemmatheca.TypeTheory.STLC.Semantics.Substitution
open Lemmatheca.Entry.DenotationalModelsOfSimplyTypedLambdaTerms

def captureBody : Deduction [.atom 0, .atom 0] (.arrow (.atom 0) (.atom 0)) :=
  .intro (.hyp 1 rfl)

def captureArgument : Deduction [.atom 0] (.atom 0) := .hyp 0 rfl

def naiveBody : Deduction [.atom 0] (.arrow (.atom 0) (.atom 0)) :=
  .intro (.hyp 0 rfl)

theorem capture_values :
    readback captureBody = .lam (.atom 0) (.var 1) ∧
    readback captureArgument = .var 0 ∧
    readback (substituteTop captureBody captureArgument) = .lam (.atom 0) (.var 1) ∧
    eval natModel (substituteTop captureBody captureArgument)
      (Env.cons (M := natModel) (A := .atom 0) (7 : Nat) (Env.empty natModel)) (3 : Nat) = (7 : Nat) ∧
    eval natModel naiveBody
      (Env.cons (M := natModel) (A := .atom 0) (7 : Nat) (Env.empty natModel)) (3 : Nat) = (3 : Nat) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Lemmatheca.Entry.SubstitutionAndSoundnessForSimplyTypedLambdaSemantics
