import Lemmatheca.LogicalRelationsBetweenSimplyTypedLambdaModels.Relations
import Lemmatheca.DenotationalModelsOfSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.LogicalRelationsBetweenSimplyTypedLambdaModels

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.Implicational
open Lemmatheca.TypeTheory.STLC.Semantics
open Lemmatheca.TypeTheory.STLC.Semantics.Logical
open Lemmatheca.Entry.DenotationalModelsOfSimplyTypedLambdaTerms

/-- A relation whose right value records whether the left value is zero. -/
def zeroTestRelation (n : Nat) (b : Bool) : Prop := b = decide (n = 0)

def zeroMaps : ∀ _ : Nat, Nat → Nat := fun _ _ => 0

theorem graph_not_functional :
    Rel (M := natModel) (N := natModel) (graph zeroMaps)
      (.arrow (.atom 0) (.atom 0)) (fun n : Nat => n) (fun _ : Nat => (0 : Nat)) ∧
    Rel (M := natModel) (N := natModel) (graph zeroMaps)
      (.arrow (.atom 0) (.atom 0)) (fun n : Nat => n) (fun n : Nat => n) ∧
    (fun _ : Nat => (0 : Nat)) ≠ (fun n : Nat => n) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (graph_arrow_iff zeroMaps 0 0 _ _).mpr (fun _ => rfl)
  · exact (graph_arrow_iff zeroMaps 0 0 _ _).mpr (fun _ => rfl)
  · intro h
    have heq := congrFun h (1 : Nat)
    exact Nat.zero_ne_one heq

theorem even_open_evaluation
    (d : Deduction [.arrow (.atom 0) (.atom 0), .atom 0] (.atom 0)) :
    ∃ k : Nat, eval natModel d
      (Env.cons (M := natModel) (A := .arrow (.atom 0) (.atom 0)) (fun n : Nat => n + 2)
        (Env.cons (M := natModel) (A := .atom 0) (0 : Nat) (Env.empty natModel))) = 2 * k := by
  apply subset_evaluation (M := natModel) (fun _ n : Nat => ∃ k : Nat, n = 2 * k)
    d (fun n : Nat => n + 2) (0 : Nat)
  · intro n hn
    rcases hn with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  · exact ⟨0, rfl⟩

theorem successor_not_related :
    ¬ Rel (M := natModel) (N := natModel)
      (restrictedDiagonal (fun _ n : Nat => n = 0))
      (.arrow (.atom 0) (.atom 0)) Nat.succ Nat.succ := by
  intro h
  have hzero := h (0 : Nat) (0 : Nat) ⟨rfl, rfl⟩
  exact Nat.noConfusion hzero.2

theorem successor_not_denoted (d : Deduction [] (.arrow (.atom 0) (.atom 0))) :
    eval natModel d (Env.empty natModel) ≠ Nat.succ := by
  intro h
  have hd := fundamental (M := natModel) (N := natModel)
    (restrictedDiagonal (fun _ n : Nat => n = 0)) d
    (empty_envs_related _ (Env.empty natModel) (Env.empty natModel))
  rw [h] at hd
  exact successor_not_related hd

end Lemmatheca.Entry.LogicalRelationsBetweenSimplyTypedLambdaModels
