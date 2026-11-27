import Mathlib.Data.List.Basic

/-! Native list elimination and the explicitly specified pair-valued fold. -/
namespace Lemmatheca.TypeTheory.Lists

universe u v

theorem fold_unique {A : Type u} {B : Type v} (c : A → B → B) (z : B)
    (F : List A → B) (hzero : F [] = z)
    (hcons : ∀ a xs, F (a :: xs) = c a (F xs)) (xs : List A) :
    F xs = List.foldr c z xs := by
  induction xs with
  | nil => exact hzero
  | cons a xs ih =>
      calc
        F (a :: xs) = c a (F xs) := hcons a xs
        _ = c a (List.foldr c z xs) := congrArg (c a) ih
        _ = List.foldr c z (a :: xs) := rfl

def statistics (xs : List Nat) : Nat × Nat :=
  List.foldr (fun a p => (Nat.succ p.1, a + p.2)) (0, 0) xs

theorem statistics_spec (xs : List Nat) :
    statistics xs = (xs.length, List.foldr Nat.add 0 xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change (Nat.succ (statistics xs).1, a + (statistics xs).2) =
        (Nat.succ xs.length, a + List.foldr Nat.add 0 xs)
      rw [ih]

end Lemmatheca.TypeTheory.Lists
