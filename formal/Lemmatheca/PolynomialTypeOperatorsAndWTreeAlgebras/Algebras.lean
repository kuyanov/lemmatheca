import Mathlib.Data.PFunctor.Univariate.Basic
import Lemmatheca.WellFoundedTreeTypes.Trees

/-! Ordinary native polynomial algebras and their specified underlying maps. -/

universe u v w x y

namespace Lemmatheca.TypeTheory.Polynomial

def AlgebraData (P : PFunctor.{u, v}) : Type (max u v (w + 1)) :=
  Σ C : Type w, P.Obj C → C

variable {P : PFunctor.{u, v}} {C : Type w} {D : Type x} {E : Type y}

def IsHom (s : P.Obj C → C) (t : P.Obj D → D) (f : C → D) : Prop :=
  ∀ q, f (s q) = t (P.map f q)

theorem hom_iff_clauses (s : P.Obj C → C) (t : P.Obj D → D) (f : C → D) :
    IsHom s t f ↔ ∀ a r,
      f (s (PFunctor.Obj.mk a r)) = t (PFunctor.Obj.mk a (fun b => f (r b))) := by
  constructor
  · intro h a r
    exact h (PFunctor.Obj.mk a r)
  · intro h q
    obtain ⟨a, r⟩ := q
    exact h a r

theorem hom_iff_square (s : P.Obj C → C) (t : P.Obj D → D) (f : C → D) :
    IsHom s t f ↔ f ∘ s = t ∘ P.map f := by
  constructor
  · intro h
    exact funext h
  · intro h q
    exact congrFun h q

theorem hom_id (s : P.Obj C → C) : IsHom s s id := by
  intro q
  change s q = s (P.map id q)
  rw [P.id_map]

theorem hom_comp {s : P.Obj C → C} {t : P.Obj D → D} {r : P.Obj E → E}
    {f : C → D} {g : D → E} (hf : IsHom s t f) (hg : IsHom t r g) :
    IsHom s r (g ∘ f) := by
  intro q
  change g (f (s q)) = r (P.map (g ∘ f) q)
  calc
    g (f (s q)) = g (t (P.map f q)) := congrArg g (hf q)
    _ = r (P.map g (P.map f q)) := hg (P.map f q)
    _ = r (P.map (g ∘ f) q) := congrArg r (P.map_map f g q)

theorem fold_hom (s : P.Obj C → C) :
    IsHom (P := P) WType.ofSigma s (WType.elim C s) := by
  intro q
  obtain ⟨a, r⟩ := q
  exact WTrees.fold_beta s a r

theorem fold_fusion {s : P.Obj C → C} {t : P.Obj D → D} {h : C → D}
    (hh : IsHom s t h) :
    h ∘ WType.elim C s = WType.elim D t := by
  apply WTrees.fold_unique t
  intro a r
  exact (hom_iff_clauses (P := P) WType.ofSigma t _).mp
    (hom_comp (fold_hom s) hh) a r

end Lemmatheca.TypeTheory.Polynomial
