import Mathlib.Data.W.Basic

/-! Native W-trees, their recurrences, and the child-first accessibility relation. -/

universe u v w

namespace Lemmatheca.TypeTheory.WTrees

variable {A : Type u} {B : A → Type v}

theorem rec_beta {E : WType B → Sort w}
    (e : (a : A) → (f : B a → WType B) → ((b : B a) → E (f b)) → E (WType.mk a f))
    (a : A) (f : B a → WType B) :
    WType.rec e (WType.mk a f) = e a f (fun b => WType.rec e (f b)) := by
  rfl

def IsLeaf (t : WType B) : Prop := IsEmpty (B (WType.toSigma t).1)

def leaf (a : A) (z : B a → Empty) : WType B :=
  WType.mk a (fun b => (z b).elim)

theorem leaf_isLeaf (a : A) (z : B a → Empty) : IsLeaf (leaf a z) := by
  exact ⟨fun b => (z b).elim⟩

theorem no_tree_of_positions (c : (a : A) → B a) : IsEmpty (WType B) := by
  refine ⟨fun t => ?_⟩
  induction t with
  | mk a _ ih => exact ih (c a)

theorem fold_beta {C : Type w} (alg : (Σ a : A, B a → C) → C)
    (a : A) (f : B a → WType B) :
    WType.elim C alg (WType.mk a f) =
      alg ⟨a, fun b => WType.elim C alg (f b)⟩ := by
  rfl

theorem dependent_unique {E : WType B → Sort w}
    (e : (a : A) → (f : B a → WType B) → ((b : B a) → E (f b)) → E (WType.mk a f))
    (g h : (t : WType B) → E t)
    (hg : ∀ a f, g (WType.mk a f) = e a f (fun b => g (f b)))
    (hh : ∀ a f, h (WType.mk a f) = e a f (fun b => h (f b))) : g = h := by
  apply funext
  intro t
  induction t with
  | mk a f ih =>
    calc
      g (WType.mk a f) = e a f (fun b => g (f b)) := hg a f
      _ = e a f (fun b => h (f b)) := congrArg (e a f) (funext ih)
      _ = h (WType.mk a f) := (hh a f).symm

theorem fold_unique {C : Type w} (alg : (Σ a : A, B a → C) → C)
    (q : WType B → C)
    (hq : ∀ a f, q (WType.mk a f) = alg ⟨a, fun b => q (f b)⟩) :
    q = WType.elim C alg := by
  exact dependent_unique (fun a _ r => alg ⟨a, r⟩) q (WType.elim C alg)
    hq (fold_beta alg)

def ImmediateChild (s t : WType B) : Prop :=
  ∃ b : B (WType.toSigma t).1, (WType.toSigma t).2 b = s

theorem child_mk (a : A) (f : B a → WType B) (b : B a) :
    ImmediateChild (f b) (WType.mk a f) := by
  exact ⟨b, rfl⟩

theorem child_accessible (t : WType B) : Acc ImmediateChild t := by
  induction t with
  | mk a f ih =>
    refine Acc.intro _ ?_
    intro s hs
    change ∃ b : B a, f b = s at hs
    obtain ⟨b, rfl⟩ := hs
    exact ih b

theorem child_wellFounded : WellFounded (ImmediateChild (B := B)) := by
  exact ⟨child_accessible⟩

end Lemmatheca.TypeTheory.WTrees
