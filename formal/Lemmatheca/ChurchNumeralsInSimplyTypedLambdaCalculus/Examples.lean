import Lemmatheca.ChurchNumeralsInSimplyTypedLambdaCalculus.Semantics
import Lemmatheca.DenotationalModelsOfSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.ChurchNumeralsInSimplyTypedLambdaCalculus

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.Church
open Lemmatheca.TypeTheory.STLC.Semantics
open Lemmatheca.Entry.DenotationalModelsOfSimplyTypedLambdaTerms

theorem numeral_nat_read (Γ : Ctx) (n : Nat) (η : Env natModel Γ) :
    eval natModel (numeralData Γ (.atom 0) n) η Nat.succ (0 : Nat) = n := by
  have hnat : Nat.succ^[n] (0 : Nat) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]
  exact (numeral_evaluation natModel Γ (.atom 0) n η Nat.succ (0 : Nat)).trans hnat

def unitModel : Nat → Type := fun _ => Unit

theorem unit_numerals_equal (Γ : Ctx) (m n : Nat) :
    eval unitModel (numeralData Γ (.atom 0) m) =
      eval unitModel (numeralData Γ (.atom 0) n) := by
  funext η f x
  exact Subsingleton.elim (α := Unit) _ _

end Lemmatheca.Entry.ChurchNumeralsInSimplyTypedLambdaCalculus
