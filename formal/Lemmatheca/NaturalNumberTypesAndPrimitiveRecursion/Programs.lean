import Lemmatheca.DependentFunctionTypes.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Fin.Basic

/-! Native natural-number elimination and the specified typed recursive programs. -/

universe u

namespace Lemmatheca.TypeTheory.NaturalNumbers

/-- Pointwise uniqueness for the supplied dependent base and step data. -/
theorem induction_unique {C : Nat → Type u} (z : C 0)
    (s : (n : Nat) → C n → C (n + 1)) (f : (n : Nat) → C n)
    (hzero : f 0 = z) (hstep : ∀ n, f (n + 1) = s n (f n)) (n : Nat) :
    f n = Nat.rec (motive := C) z s n := by
  induction n with
  | zero => exact hzero
  | succ n ih =>
      calc
        f (n + 1) = s n (f n) := hstep n
        _ = s n (Nat.rec (motive := C) z s n) := congrArg (s n) ih
        _ = Nat.rec (motive := C) z s (n + 1) := rfl

theorem rec_two {X : Type u} (x₀ : X) (a : Nat → X → X) :
    Nat.rec (motive := fun _ => X) x₀ a 2 = a 1 (a 0 x₀) := by
  rfl

theorem rec_three {X : Type u} (x₀ : X) (a : Nat → X → X) :
    Nat.rec (motive := fun _ => X) x₀ a 3 = a 2 (a 1 (a 0 x₀)) := by
  rfl

def double : Nat → Nat :=
  Nat.rec 0 (fun _ r => Nat.succ (Nat.succ r))

theorem double_zero : double 0 = 0 := by
  rfl

theorem double_succ (n : Nat) : double (n + 1) = Nat.succ (Nat.succ (double n)) := by
  rfl

def addLeft : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) id (fun _ g b => Nat.succ (g b))

theorem addLeft_zero (b : Nat) : addLeft 0 b = b := by
  rfl

theorem addLeft_succ (a b : Nat) : addLeft (a + 1) b = Nat.succ (addLeft a b) := by
  rfl

theorem addLeft_zero_right (a : Nat) : addLeft a 0 = a := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [addLeft_succ] using congrArg Nat.succ ih

theorem addLeft_succ_right (a b : Nat) : addLeft a (b + 1) = Nat.succ (addLeft a b) := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [addLeft_succ] using congrArg Nat.succ ih

theorem addLeft_assoc (a b c : Nat) :
    addLeft (addLeft a b) c = addLeft a (addLeft b c) := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [addLeft_succ] using congrArg Nat.succ ih

theorem addLeft_comm (a b : Nat) : addLeft a b = addLeft b a := by
  induction a with
  | zero => simpa only [addLeft_zero] using (addLeft_zero_right b).symm
  | succ a ih => rw [addLeft_succ, addLeft_succ_right, ih]

theorem addLeft_eq_add (a b : Nat) : addLeft a b = a + b := by
  induction b with
  | zero => exact addLeft_zero_right a
  | succ b ih =>
      calc
        addLeft a (b + 1) = Nat.succ (addLeft a b) := addLeft_succ_right a b
        _ = Nat.succ (a + b) := congrArg Nat.succ ih
        _ = a + (b + 1) := (Nat.add_succ a b).symm

theorem double_eq_addLeft (n : Nat) : double n = addLeft n n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [double_succ, addLeft_succ, addLeft_succ_right] using
        congrArg (fun k => Nat.succ (Nat.succ k)) ih

theorem double_eq_add (n : Nat) : double n = n + n := by
  exact (double_eq_addLeft n).trans (addLeft_eq_add n n)

def indexSection : Lemmatheca.TypeTheory.DependentFunctions.Section (fun n => Fin (n + 1)) :=
  Nat.rec (motive := fun n => Fin (n + 1)) 0 (fun _ i => i.succ)

theorem indexSection_zero : indexSection 0 = (0 : Fin 1) := by
  rfl

theorem indexSection_succ (n : Nat) : indexSection (n + 1) = (indexSection n).succ := by
  rfl

theorem indexSection_val (n : Nat) : (indexSection n).val = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem indexSection_eq_last (n : Nat) : indexSection n = Fin.last n := by
  apply Fin.ext
  exact indexSection_val n

end Lemmatheca.TypeTheory.NaturalNumbers
