import Lemmatheca.WellFoundedTreeTypes.Trees
import Mathlib.Data.Nat.Basic

/-! A binary fold, a dependent leaf-address program, and unbounded finite spines. -/

namespace Lemmatheca.TypeTheory.WTrees.Examples

inductive BinaryLabel where
  | tip
  | fork

def BinaryArity : BinaryLabel → Type
  | .tip => Empty
  | .fork => Bool

abbrev BinaryTree := WType BinaryArity

def tip : BinaryTree := leaf BinaryLabel.tip id

def fork (s t : BinaryTree) : BinaryTree :=
  WType.mk BinaryLabel.fork (fun b => match b with | false => s | true => t)

def leafAlgebra : (Σ a : BinaryLabel, BinaryArity a → Nat) → Nat
  | ⟨.tip, _⟩ => 1
  | ⟨.fork, r⟩ => r false + r true

def leafCount : BinaryTree → Nat := WType.elim Nat leafAlgebra

def three : BinaryTree := fork tip (fork tip tip)

theorem leafCount_tip : leafCount tip = 1 := by
  rfl

theorem leafCount_fork (s t : BinaryTree) :
    leafCount (fork s t) = leafCount s + leafCount t := by
  rfl

theorem leafCount_three : leafCount three = 3 := by
  rfl

theorem leafCount_positive (t : BinaryTree) : 1 ≤ leafCount t := by
  induction t with
  | mk a f ih =>
    cases a with
    | tip => exact Nat.le_refl 1
    | fork =>
      change 1 ≤ leafCount (f false) + leafCount (f true)
      exact Nat.le_trans (ih false) (Nat.le_add_right _ _)

def Addr : BinaryTree → Type :=
  WType.rec fun a _ ih => match a with
    | .tip => Unit
    | .fork => ih false ⊕ ih true

def leftmost : (t : BinaryTree) → Addr t
  | .mk .tip _ => ()
  | .mk .fork f => Sum.inl (leftmost (f false))

theorem Addr_tip : Addr tip = Unit := by
  rfl

theorem Addr_fork (s t : BinaryTree) : Addr (fork s t) = (Addr s ⊕ Addr t) := by
  rfl

theorem leftmost_tip : leftmost tip = () := by
  rfl

theorem leftmost_fork (s t : BinaryTree) :
    leftmost (fork s t) = Sum.inl (leftmost s) := by
  rfl

theorem leftmost_three : leftmost three = Sum.inl () := by
  rfl

inductive InfiniteLabel where
  | end
  | next
  | many

def InfiniteArity : InfiniteLabel → Type
  | .end => Empty
  | .next => Unit
  | .many => Nat

abbrev InfiniteTree := WType InfiniteArity

def zeroSpine : InfiniteTree := leaf InfiniteLabel.end id

def nextSpine (t : InfiniteTree) : InfiniteTree :=
  WType.mk InfiniteLabel.next (fun _ => t)

def spine : Nat → InfiniteTree
  | 0 => zeroSpine
  | n + 1 => nextSpine (spine n)

def unbounded : InfiniteTree := WType.mk InfiniteLabel.many spine

def ChildChain : Nat → InfiniteTree → InfiniteTree → Prop
  | 0, s, t => s = t
  | n + 1, s, t => ∃ r, ChildChain n s r ∧ ImmediateChild r t

theorem spine_chain (n : Nat) : ChildChain n zeroSpine (spine n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ⟨spine n, ih, child_mk InfiniteLabel.next (fun _ => spine n) ()⟩

theorem unbounded_chain (n : Nat) : ChildChain (n + 1) zeroSpine unbounded := by
  exact ⟨spine n, spine_chain n, child_mk (B := InfiniteArity) InfiniteLabel.many spine n⟩

theorem spine_rank_bound (H : InfiniteTree → Nat)
    (hH : ∀ s t, ImmediateChild s t → H s < H t) (n : Nat) :
    n ≤ H (spine n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hs : H (spine n) < H (spine (n + 1)) :=
      hH _ _ (child_mk InfiniteLabel.next (fun _ => spine n) ())
    exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.succ_le_of_lt hs)

theorem no_natural_rank :
    ¬∃ H : InfiniteTree → Nat, ∀ s t, ImmediateChild s t → H s < H t := by
  rintro ⟨H, hH⟩
  have hb := spine_rank_bound H hH (H unbounded)
  have hc : H (spine (H unbounded)) < H unbounded :=
    hH _ _ (child_mk (B := InfiniteArity) InfiniteLabel.many spine (H unbounded))
  exact Nat.not_lt_of_ge hb hc

end Lemmatheca.TypeTheory.WTrees.Examples
