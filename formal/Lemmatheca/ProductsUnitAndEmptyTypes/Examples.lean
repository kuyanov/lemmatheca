import Lemmatheca.ProductsUnitAndEmptyTypes.Programs

namespace Lemmatheca.Entry.ProductsUnitAndEmptyTypes

open Lemmatheca.TypeTheory.ProductsUnitAndEmptyTypes

universe u v

def numberSwitch : Nat × Bool → Nat × Bool
  | (n, false) => (n, true)
  | (n, true) => (n + 1, false)

theorem numberSwitch_four : numberSwitch (4, true) = (5, false) := by
  rfl

theorem numberSwitch_twice (n : Nat) (b : Bool) :
    numberSwitch (numberSwitch (n, b)) = (n + 1, b) := by
  cases b <;> rfl

theorem numberSwitch_not_self_inverse :
    numberSwitch (numberSwitch (0, false)) ≠ (0, false) := by
  decide

theorem curry_addition :
    Function.curry (fun p : Nat × Nat => p.1 + p.2) 2 3 = 5 := by
  rfl

theorem boolean_pairs_differ :
    (true, false) ≠ (true, true) := by
  decide

/-- The exact refuting program at the obstructing instance. -/
def rejectUnitEmptyFill
    (f : PUnit.{u + 1} → PUnit.{u + 1} × PEmpty.{v + 1}) : PEmpty.{v + 1} :=
  (f PUnit.unit).2

/-- A proposed construction for all types has this impossible instance. -/
def rejectUniformFill
    (f : (A B : Type u) → A → A × B) : PEmpty.{u + 1} :=
  (f PUnit PEmpty PUnit.unit).2

/-- Supplying the second field makes the requested constructor available. -/
def fillWith {A : Type u} {B : Type v} (b : B) : A → A × B := fun a => (a, b)

end Lemmatheca.Entry.ProductsUnitAndEmptyTypes
