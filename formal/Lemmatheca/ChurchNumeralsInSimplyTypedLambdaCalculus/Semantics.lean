import Lemmatheca.ChurchNumeralsInSimplyTypedLambdaCalculus.Computation
import Lemmatheca.SubstitutionAndSoundnessForSimplyTypedLambdaSemantics.Soundness
import Mathlib.Logic.Function.Iterate

universe u

namespace Lemmatheca.TypeTheory.STLC.Church

open Implicational Semantics

theorem iterateData_evaluation (M : Nat → Type u) {Γ : Ctx} {A : Ty}
    (f : Deduction Γ (.arrow A A)) (x : Deduction Γ A) (n : Nat) (η : Env M Γ) :
    eval M (iterateData f x n) η = (eval M f η)^[n] (eval M x η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change eval M f η (eval M (iterateData f x n) η) = _
    rw [ih]
    exact (Function.iterate_succ_apply' (α := Interpret M A) (eval M f η) n (eval M x η)).symm

theorem numeral_evaluation (M : Nat → Type u) (Γ : Ctx) (A : Ty) (n : Nat)
    (η : Env M Γ) (f : Interpret M A → Interpret M A) (x : Interpret M A) :
    eval M (numeralData Γ A n) η f x = f^[n] x := by
  exact iterateData_evaluation M (Γ := A :: .arrow A A :: Γ) (A := A)
    (.hyp 1 rfl) (.hyp 0 rfl) n
    (Env.cons (M := M) (A := A) x (Env.cons (M := M) (A := .arrow A A) f η))

theorem successor_evaluation (M : Nat → Type u) (Γ : Ctx) (A : Ty) (n : Nat)
    (η : Env M Γ) (f : Interpret M A → Interpret M A) (x : Interpret M A) :
    eval M (.elim (successorData Γ A) (numeralData Γ A n)) η f x = f^[n + 1] x := by
  let d : Deduction Γ (numeralTy A) := .elim (successorData Γ A) (numeralData Γ A n)
  have h : BetaSteps (readback d) (readback (numeralData Γ A (n + 1))) := by
    simpa only [d, readback, successorData_readback, numeralData_readback] using successor_computation A n
  have heq := Semantics.Substitution.betaSteps_eval_eq M d (numeralData Γ A (n + 1)) h
  have hp := congrArg (fun g : Env M Γ → Interpret M (numeralTy A) => g η f x) heq
  exact hp.trans (numeral_evaluation M Γ A (n + 1) η f x)

theorem addition_evaluation (M : Nat → Type u) (Γ : Ctx) (A : Ty) (m n : Nat)
    (η : Env M Γ) (f : Interpret M A → Interpret M A) (x : Interpret M A) :
    eval M (.elim (.elim (additionData Γ A) (numeralData Γ A m)) (numeralData Γ A n))
      η f x = f^[m + n] x := by
  let d : Deduction Γ (numeralTy A) := .elim (.elim (additionData Γ A) (numeralData Γ A m)) (numeralData Γ A n)
  have h : BetaSteps (readback d) (readback (numeralData Γ A (m + n))) := by
    simpa only [d, readback, additionData_readback, numeralData_readback] using addition_computation A m n
  have heq := Semantics.Substitution.betaSteps_eval_eq M d (numeralData Γ A (m + n)) h
  have hp := congrArg (fun g : Env M Γ → Interpret M (numeralTy A) => g η f x) heq
  exact hp.trans (numeral_evaluation M Γ A (m + n) η f x)

theorem multiplication_evaluation (M : Nat → Type u) (Γ : Ctx) (A : Ty) (m n : Nat)
    (η : Env M Γ) (f : Interpret M A → Interpret M A) (x : Interpret M A) :
    eval M (.elim (.elim (multiplicationData Γ A) (numeralData Γ A m)) (numeralData Γ A n))
      η f x = f^[m * n] x := by
  let d : Deduction Γ (numeralTy A) := .elim (.elim (multiplicationData Γ A) (numeralData Γ A m)) (numeralData Γ A n)
  have h : BetaSteps (readback d) (readback (numeralData Γ A (m * n))) := by
    simpa only [d, readback, multiplicationData_readback, numeralData_readback] using multiplication_computation A m n
  have heq := Semantics.Substitution.betaSteps_eval_eq M d (numeralData Γ A (m * n)) h
  have hp := congrArg (fun g : Env M Γ → Interpret M (numeralTy A) => g η f x) heq
  exact hp.trans (numeral_evaluation M Γ A (m * n) η f x)

end Lemmatheca.TypeTheory.STLC.Church
