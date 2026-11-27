import Lemmatheca.IdentityTypesAndTransport.Identity
import Mathlib.Data.List.Basic

/-! A native indexed inductive vector family, with explicit arithmetic transport
in append and bridges to the native list operations. -/

universe u v w

namespace Lemmatheca.TypeTheory.IndexedVectors
open Lemmatheca.TypeTheory.Identity

inductive Vec (A : Type u) : Nat → Type u
  | nil : Vec A 0
  | cons {n : Nat} : A → Vec A n → Vec A (n + 1)

def head {A : Type u} {n : Nat} : Vec A (n + 1) → A
  | .cons a _ => a

def tail {A : Type u} {n : Nat} : Vec A (n + 1) → Vec A n
  | .cons _ v => v

def get {A : Type u} : {n : Nat} → Vec A n → Fin n → A
  | _, .nil, i => Fin.elim0 i
  | _, .cons a v, i => Fin.cases a (fun j => get v j) i

def map {A : Type u} {B : Type v} (f : A → B) :
    {n : Nat} → Vec A n → Vec B n
  | _, .nil => .nil
  | _, .cons a v => .cons (f a) (map f v)

def erase {A : Type u} : {n : Nat} → Vec A n → List A
  | _, .nil => []
  | _, .cons a v => a :: erase v

def ofList {A : Type u} : (xs : List A) → Vec A xs.length
  | [] => .nil
  | a :: xs => .cons a (ofList xs)

def castVec {A : Type u} {n m : Nat} (p : Id n m) (v : Vec A n) : Vec A m :=
  transport (Vec A) p v

def append {A : Type u} : {n m : Nat} → Vec A n → Vec A m → Vec A (n + m)
  | 0, m, .nil, w => castVec (fromEq (Nat.zero_add m).symm) w
  | n + 1, m, .cons a v, w =>
      castVec (fromEq (Nat.succ_add n m).symm) (.cons a (append v w))

theorem zero_eq_nil {A : Type u} (v : Vec A 0) : v = .nil := by
  cases v
  rfl

theorem head_tail {A : Type u} {n : Nat} (v : Vec A (n + 1)) :
    v = .cons (head v) (tail v) := by
  cases v
  rfl

theorem map_id {A : Type u} {n : Nat} (v : Vec A n) : map id v = v := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (Vec.cons a) ih

theorem map_comp {A : Type u} {B : Type v} {D : Type w}
    (f : A → B) (g : B → D) {n : Nat} (v : Vec A n) :
    map g (map f v) = map (g ∘ f) v := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (Vec.cons (g (f a))) ih

theorem get_map {A : Type u} {B : Type v} (f : A → B) {n : Nat}
    (v : Vec A n) (i : Fin n) : get (map f v) i = f (get v i) := by
  induction v with
  | nil => exact Fin.elim0 i
  | cons a v ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact ih j

theorem erase_length {A : Type u} {n : Nat} (v : Vec A n) :
    (erase v).length = n := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (fun k => k + 1) ih

theorem erase_injective {A : Type u} {n : Nat} :
    Function.Injective (@erase A n) := by
  intro v
  induction v with
  | nil =>
      intro w h
      cases w
      rfl
  | cons a v ih =>
      intro w h
      cases w with
      | cons b w =>
          have hparts : a = b ∧ erase v = erase w := List.cons.inj h
          obtain ⟨rfl, htail⟩ := hparts
          exact congrArg (Vec.cons a) (ih htail)

theorem erase_map {A : Type u} {B : Type v} (f : A → B) {n : Nat}
    (v : Vec A n) : erase (map f v) = List.map f (erase v) := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (List.cons (f a)) ih

theorem erase_ofList {A : Type u} (xs : List A) : erase (ofList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

theorem erase_cast {A : Type u} {n m : Nat} (p : Id n m) (v : Vec A n) :
    erase (castVec p v) = erase v := by
  cases p
  rfl

theorem cast_ofList_erase {A : Type u} {n : Nat} (v : Vec A n) :
    castVec (fromEq (erase_length v)) (ofList (erase v)) = v := by
  apply erase_injective
  rw [erase_cast, erase_ofList]

theorem erase_append {A : Type u} {n m : Nat} (v : Vec A n) (w : Vec A m) :
    erase (append v w) = erase v ++ erase w := by
  induction v with
  | nil =>
      change erase (castVec (fromEq (Nat.zero_add m).symm) w) = [] ++ erase w
      rw [erase_cast]
      rfl
  | cons a v ih =>
      change erase (castVec _ (.cons a (append v w))) = (a :: erase v) ++ erase w
      rw [erase_cast]
      exact congrArg (List.cons a) ih

theorem map_append {A : Type u} {B : Type v} (f : A → B)
    {n m : Nat} (v : Vec A n) (w : Vec A m) :
    map f (append v w) = append (map f v) (map f w) := by
  apply erase_injective
  rw [erase_map, erase_append, erase_append, erase_map, erase_map, List.map_append]

end Lemmatheca.TypeTheory.IndexedVectors
