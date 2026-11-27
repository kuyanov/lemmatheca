import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Prod.Lex

/-! Native dependent well-founded recursion and one specified pair-valued program.
The relation's first argument is the recursive predecessor. -/

universe u v

namespace Lemmatheca.TypeTheory.WellFoundedRecursion

theorem recursion_unique {X : Sort u} {R : X → X → Prop} {C : X → Sort v}
    (w : WellFounded R) (F : (x : X) → ((y : X) → R y x → C y) → C x)
    (f g : (x : X) → C x)
    (hf : ∀ x, f x = F x (fun y _ => f y))
    (hg : ∀ x, g x = F x (fun y _ => g y)) : f = g := by
  apply funext
  intro x
  exact w.induction x fun x ih => by
    calc
      f x = F x (fun y _ => f y) := hf x
      _ = F x (fun y _ => g y) :=
        congrArg (F x) (funext fun y => funext fun hy => ih y hy)
      _ = g x := (hg x).symm

def divisionStep (n : Nat) (smaller : (m : Nat) → m < n → Nat × Nat) : Nat × Nat :=
  if hn : n < 2 then (0, n)
  else
    let previous := smaller (n - 2)
      (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (Nat.le_of_not_gt hn))
        (Nat.zero_lt_succ 1))
    (previous.1 + 1, previous.2)

def divideTwo : Nat → Nat × Nat :=
  WellFounded.fix Nat.lt_wfRel.wf divisionStep

theorem divideTwo_zero : divideTwo 0 = (0, 0) := by
  change WellFounded.fix Nat.lt_wfRel.wf divisionStep 0 = (0, 0)
  rw [WellFounded.fix_eq]
  rfl

theorem divideTwo_one : divideTwo 1 = (0, 1) := by
  change WellFounded.fix Nat.lt_wfRel.wf divisionStep 1 = (0, 1)
  rw [WellFounded.fix_eq]
  rfl

theorem divideTwo_add_two (n : Nat) :
    divideTwo (n + 2) = ((divideTwo n).1 + 1, (divideTwo n).2) := by
  have hn : ¬n + 2 < 2 := by omega
  change WellFounded.fix Nat.lt_wfRel.wf divisionStep (n + 2) = _
  rw [WellFounded.fix_eq]
  simp only [divisionStep, dite_eq_right hn]
  rw [show n + 2 - 2 = n by omega]
  rfl

theorem divideTwo_spec (n : Nat) :
    n = 2 * (divideTwo n).1 + (divideTwo n).2 ∧ (divideTwo n).2 < 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq := WellFounded.fix_eq Nat.lt_wfRel.wf divisionStep n
    change divideTwo n = divisionStep n (fun m _ => divideTwo m) at heq
    by_cases hn : n < 2
    · simp [heq, divisionStep, hn]
    · have hlt : n - 2 < n := Nat.sub_lt (by omega) (by decide)
      have hs := ih (n - 2) hlt
      have hQ : divideTwo n = ((divideTwo (n - 2)).1 + 1, (divideTwo (n - 2)).2) := by
        rw [heq]
        simp [divisionStep, hn]
      simp only [hQ]
      constructor
      · omega
      · exact hs.2

theorem divideTwo_unique (n : Nat) (p : Nat × Nat)
    (h : n = 2 * p.1 + p.2) (hr : p.2 < 2) : p = divideTwo n := by
  have hs := divideTwo_spec n
  have hq : p.1 = (divideTwo n).1 := by omega
  have hrem : p.2 = (divideTwo n).2 := by omega
  exact Prod.ext hq hrem

end Lemmatheca.TypeTheory.WellFoundedRecursion
