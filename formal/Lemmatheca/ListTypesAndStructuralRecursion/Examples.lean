import Lemmatheca.ListTypesAndStructuralRecursion.Programs

namespace Lemmatheca.Entry.ListTypesAndStructuralRecursion
open Lemmatheca.TypeTheory.Lists

universe u v

theorem repeated_entries {A : Type u} (a : A) :
    ([a, a] : List A).length = 2 ∧ ([a] : List A).length = 1 := by
  exact ⟨rfl, rfl⟩

theorem fold_two {A : Type u} {B : Type v} (c : A → B → B) (z : B) (a b : A) :
    List.foldr c z [a, b] = c a (c b z) := by
  rfl

theorem append_two_one {A : Type u} (a b c : A) :
    [a, b] ++ [c] = [a, b, c] := by
  rfl

theorem map_successor : List.map Nat.succ [0, 2] = [1, 3] := by
  rfl

theorem length_three {A : Type u} (a b c : A) :
    ([a, b, c] : List A).length = 3 := by
  rfl

theorem statistics_two_five_one : statistics [2, 5, 1] = (3, 8) := by
  rfl

theorem order_matters :
    let c : Nat → Nat → Nat := fun a r => a + 2 * r
    List.foldr c 0 [1, 2] = 5 ∧ c 2 (c 1 0) = 4 ∧
      List.foldr c 0 [1, 2] ≠ c 2 (c 1 0) := by
  decide

theorem length_not_recovery :
    let f : Nat → Nat := fun _ => 0
    List.map f [1] = [0] ∧ ([0] : List Nat).length = 1 ∧ ([1] : List Nat).length = 1 ∧
      ([0] : List Nat) ≠ [1] ∧ List.map f [0] = List.map f [1] ∧
      ¬ Function.Injective (List.map f) := by
  dsimp only
  have hne : ([0] : List Nat) ≠ [1] := by decide
  exact ⟨rfl, rfl, rfl, hne, rfl, fun h => hne (h rfl)⟩

theorem fusion_without_base_fails :
    let c : PUnit.{1} → Nat → Nat := fun _ b => b
    let d : PUnit.{1} → Nat → Nat := fun _ r => r
    let h : Nat → Nat := fun _ => 1
    (∀ a b, h (c a b) = d a (h b)) ∧
      h (List.foldr c 0 []) ≠ List.foldr d 0 [] := by
  dsimp only
  exact ⟨fun _ _ => rfl, by decide⟩

theorem fusion_without_step_fails :
    let c : PUnit.{1} → Nat → Nat := fun _ b => b
    let d : PUnit.{1} → Nat → Nat := fun _ r => Nat.succ r
    let h : Nat → Nat := id
    h 0 = 0 ∧
      h (List.foldr c 0 [PUnit.unit]) = 0 ∧ List.foldr d 0 [PUnit.unit] = 1 ∧
      h (List.foldr c 0 [PUnit.unit]) ≠ List.foldr d 0 [PUnit.unit] := by
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide⟩

end Lemmatheca.Entry.ListTypesAndStructuralRecursion
