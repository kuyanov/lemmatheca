import Lemmatheca.NaturalNumberTypesAndPrimitiveRecursion.Programs

namespace Lemmatheca.Entry.NaturalNumberTypesAndPrimitiveRecursion

open Lemmatheca.TypeTheory.NaturalNumbers

theorem double_three : double 3 = 6 := by
  rfl

theorem addLeft_two_three : addLeft 2 3 = 5 := by
  rfl

theorem successor_equation_does_not_determine :
    (∀ n : Nat, id (n + 1) = Nat.succ (id n)) ∧
      (∀ n : Nat, Nat.succ (n + 1) = Nat.succ (Nat.succ n)) ∧
      (id : Nat → Nat) ≠ Nat.succ := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro h
  exact Nat.succ_ne_zero 0 (congrFun h 0).symm

end Lemmatheca.Entry.NaturalNumberTypesAndPrimitiveRecursion
