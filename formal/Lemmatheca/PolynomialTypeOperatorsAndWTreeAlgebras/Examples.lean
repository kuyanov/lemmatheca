import Lemmatheca.PolynomialTypeOperatorsAndWTreeAlgebras.Algebras
import Lemmatheca.WellFoundedTreeTypes.Examples

/-! Doubling preserves a binary algebra, while successor fails on an actual tree. -/

namespace Lemmatheca.TypeTheory.Polynomial.Examples

open WTrees.Examples

def binary : PFunctor := ⟨BinaryLabel, BinaryArity⟩

def doubleAlgebra : binary.Obj Nat → Nat
  | ⟨.tip, _⟩ => 2
  | ⟨.fork, r⟩ => r false + r true

def double (n : Nat) : Nat := 2 * n

theorem double_hom : IsHom (P := binary) leafAlgebra doubleAlgebra double := by
  apply (hom_iff_clauses (P := binary) leafAlgebra doubleAlgebra double).mpr
  intro a r
  cases a with
  | tip => rfl
  | fork =>
    change 2 * (r false + r true) = 2 * r false + 2 * r true
    exact Nat.mul_add 2 (r false) (r true)

theorem double_fold (t : BinaryTree) :
    WType.elim Nat doubleAlgebra t = 2 * leafCount t := by
  exact (congrFun (fold_fusion double_hom) t).symm

theorem double_fold_three : WType.elim Nat doubleAlgebra three = 6 := by
  rfl

theorem shift_tip (r : Empty → Nat) :
    Nat.succ (leafAlgebra (PFunctor.Obj.mk (P := binary) BinaryLabel.tip r)) =
      doubleAlgebra (binary.map Nat.succ (PFunctor.Obj.mk (P := binary) BinaryLabel.tip r)) := by
  rfl

def zeroFork : binary.Obj Nat := PFunctor.Obj.mk (P := binary) BinaryLabel.fork (fun _ => 0)

theorem shift_failed_package :
    Nat.succ (leafAlgebra zeroFork) = 1 ∧
      doubleAlgebra (binary.map Nat.succ zeroFork) = 2 := by
  exact ⟨rfl, rfl⟩

theorem shift_not_hom : ¬ IsHom (P := binary) leafAlgebra doubleAlgebra Nat.succ := by
  intro h
  have hh := h zeroFork
  change 1 = 2 at hh
  exact (by decide : (1 : Nat) ≠ 2) hh

def twoLeaves : BinaryTree := fork tip tip

theorem shift_failed_tree :
    Nat.succ (leafCount twoLeaves) = 3 ∧ WType.elim Nat doubleAlgebra twoLeaves = 4 := by
  exact ⟨rfl, rfl⟩

theorem shift_not_fusion :
    Nat.succ ∘ WType.elim Nat leafAlgebra ≠ WType.elim Nat doubleAlgebra := by
  intro h
  have hh := congrFun h twoLeaves
  change 3 = 4 at hh
  exact (by decide : (3 : Nat) ≠ 4) hh

end Lemmatheca.TypeTheory.Polynomial.Examples
