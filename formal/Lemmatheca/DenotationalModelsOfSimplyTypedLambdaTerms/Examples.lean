import Lemmatheca.DenotationalModelsOfSimplyTypedLambdaTerms.Semantics
import Lemmatheca.PropositionsAsTypesForImplicationalLogic.Examples

namespace Lemmatheca.Entry.DenotationalModelsOfSimplyTypedLambdaTerms

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.Implicational
open Lemmatheca.TypeTheory.STLC.Semantics
open Lemmatheca.Entry.PropositionsAsTypesForImplicationalLogic

universe u

theorem identity_evaluation (M : Nat → Type u) (Γ : Ctx) (A : Ty)
    (ρ : Env M Γ) (a : Interpret M A) :
    eval M (identityProof Γ A) ρ a = a := by
  rfl

theorem constant_evaluation (M : Nat → Type u) (Γ : Ctx) (A B : Ty)
    (ρ : Env M Γ) (a : Interpret M A) (b : Interpret M B) :
    eval M (constantProof Γ A B) ρ a b = a := by
  rfl

theorem composition_evaluation (M : Nat → Type u) (Γ : Ctx) (A B C : Ty)
    (ρ : Env M Γ) (f : Interpret M B → Interpret M C)
    (g : Interpret M A → Interpret M B) (a : Interpret M A) :
    eval M (compositionProof Γ A B C) ρ f g a = f (g a) := by
  rfl

def natModel : Nat → Type := fun _ => Nat

def boolModel : Nat → Type := fun _ => Bool

def emptyBoolModel : Nat → Type
  | 0 => PEmpty
  | _ + 1 => Bool

theorem composition_numeric :
    eval natModel (compositionProof [] (.atom 0) (.atom 0) (.atom 0))
      (Env.empty natModel) (fun n : Nat => n + 1) (fun n : Nat => 2 * n) (3 : Nat) = (7 : Nat) := by
  rfl

def openApplication (A B : Ty) : Deduction [.arrow A B, A] B :=
  .elim (.hyp 0 rfl) (.hyp 1 rfl)

theorem openApplication_readback (A B : Ty) :
    readback (openApplication A B) = .app (.var 0) (.var 1) := by
  rfl

theorem openApplication_evaluation (M : Nat → Type u) (A B : Ty)
    (ρ : Env M [.arrow A B, A]) :
    eval M (openApplication A B) ρ =
      ρ (Lookup.zero [A] (.arrow A B)) (ρ (show Lookup [.arrow A B, A] 1 A from rfl)) := by
  rfl

def openNatEnv (n : Nat) : Env natModel [.arrow (.atom 0) (.atom 0), .atom 0] :=
  Env.cons (M := natModel) (A := .arrow (.atom 0) (.atom 0)) (Γ := [.atom 0])
    (fun x : Nat => x + 1)
    (Env.cons (M := natModel) (A := .atom 0) (Γ := []) n (Env.empty natModel))

theorem openApplication_numeric :
    eval natModel (openApplication (.atom 0) (.atom 0)) (openNatEnv 4) = (5 : Nat) ∧
      eval natModel (openApplication (.atom 0) (.atom 0)) (openNatEnv 9) = (10 : Nat) := by
  exact ⟨rfl, rfl⟩

theorem repeated_inputs :
    let d₀ : Deduction [.atom 0, .atom 0] (.atom 0) := .hyp 0 rfl
    let d₁ : Deduction [.atom 0, .atom 0] (.atom 0) := .hyp 1 rfl
    let ρ : Env boolModel [.atom 0, .atom 0] :=
      Env.cons (M := boolModel) (A := .atom 0) (Γ := [.atom 0]) true
        (Env.cons (M := boolModel) (A := .atom 0) (Γ := []) false (Env.empty boolModel))
    let σ : Env boolModel [.atom 0, .atom 0] :=
      Env.cons (M := boolModel) (A := .atom 0) (Γ := [.atom 0]) true
        (Env.cons (M := boolModel) (A := .atom 0) (Γ := []) true (Env.empty boolModel))
    eval boolModel d₀ ρ = true ∧ eval boolModel d₁ ρ = false ∧
      eval boolModel d₀ σ = true ∧ eval boolModel d₁ σ = true ∧
      eval boolModel d₀ ≠ eval boolModel d₁ := by
  dsimp
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro h
  have hv := congrFun h
    (Env.cons (M := boolModel) (A := .atom 0) (Γ := [.atom 0]) true
      (Env.cons (M := boolModel) (A := .atom 0) (Γ := []) false (Env.empty boolModel)))
  change (true : Bool) = false at hv
  cases hv

def secondSelector (Γ : Ctx) (A : Ty) : Deduction Γ (.arrow A (.arrow A A)) :=
  .intro (.intro (.hyp 0 rfl))

theorem secondSelector_readback (Γ : Ctx) (A : Ty) :
    readback (secondSelector Γ A) = .lam A (.lam A (.var 0)) := by
  rfl

theorem secondSelector_evaluation (M : Nat → Type u) (Γ : Ctx) (A : Ty)
    (ρ : Env M Γ) (a b : Interpret M A) :
    eval M (secondSelector Γ A) ρ a b = b := by
  rfl

theorem selectors_different_without_impossible_assumption :
    eval emptyBoolModel (constantProof [] (.atom 1) (.atom 1)) ≠
      eval emptyBoolModel (secondSelector [] (.atom 1)) := by
  intro h
  have h₀ := congrFun h (Env.empty emptyBoolModel)
  have h₁ := congrFun h₀ true
  have h₂ := congrFun h₁ false
  change (true : Bool) = false at h₂
  cases h₂

theorem selectors_equal_with_impossible_assumption :
    eval emptyBoolModel (constantProof [.atom 0] (.atom 1) (.atom 1)) =
      eval emptyBoolModel (secondSelector [.atom 0] (.atom 1)) := by
  funext ρ
  exact PEmpty.elim (Env.head ρ)

end Lemmatheca.Entry.DenotationalModelsOfSimplyTypedLambdaTerms
