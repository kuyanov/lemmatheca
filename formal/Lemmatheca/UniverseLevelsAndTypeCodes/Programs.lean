import Mathlib.Control.ULift
import Mathlib.Logic.Function.Basic

/-! A specified finitary grammar of small types and its native decoder.
Universe levels remain external Lean parameters. These programs do not encode
an object dependent calculus or assume a cumulativity rule. -/

universe u v w r

namespace Lemmatheca.TypeTheory.UniverseCodes

inductive Code : Type
  | one : Code
  | zero : Code
  | nat : Code
  | sum : Code → Code → Code
  | prod : Code → Code → Code
  | arr : Code → Code → Code

def El : Code → Type
  | .one => PUnit
  | .zero => PEmpty
  | .nat => Nat
  | .sum a b => Sum (El a) (El b)
  | .prod a b => Prod (El a) (El b)
  | .arr a b => El a → El b

def twice (a : Code) : El (.arr (.arr a a) (.arr a a)) :=
  fun f x => f (f x)

def size : Code → Nat
  | .one => 0
  | .zero => 0
  | .nat => 0
  | .sum a b => size a + size b + 1
  | .prod a b => size a + size b + 1
  | .arr a b => size a + size b + 1

def chain : Nat → Code
  | 0 => .nat
  | n + 1 => .prod .one (chain n)

/-- Unlike a typeclass functor, this composition law permits distinct source,
intermediate, and target element universes. -/
theorem lift_map_composition {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (z : ULift.{r} A) :
    (ULift.map (g ∘ f) z : ULift.{r} C) =
      ULift.map g (ULift.map f z : ULift.{r} B) := by
  rfl

theorem twice_apply (a : Code) (f : El a → El a) (x : El a) :
    twice a f x = f (f x) := by
  rfl

theorem twice_identity (a : Code) (x : El a) :
    twice a id x = x := by
  rfl

theorem size_chain (n : Nat) : size (chain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + size (chain n) + 1 = n + 1
    rw [Nat.zero_add, ih]

theorem chain_injective : Function.Injective chain := by
  intro m n h
  simpa only [size_chain] using congrArg size h

end Lemmatheca.TypeTheory.UniverseCodes
