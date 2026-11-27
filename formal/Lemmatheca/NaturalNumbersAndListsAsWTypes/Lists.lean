import Lemmatheca.WellFoundedTreeTypes.Trees
import Mathlib.Data.List.Basic

/-! The source-exact Unit+alphabet Empty/Unit signature and its native List programs. -/

universe u v w

namespace Lemmatheca.TypeTheory.WData

def ListArity (X : Type u) : Unit ⊕ X → Type
  | .inl _ => Empty
  | .inr _ => Unit

abbrev ListTree (X : Type u) := WType (ListArity X)

def nilW {X : Type u} : ListTree X := WType.mk (Sum.inl ()) Empty.elim

def consW {X : Type u} (x : X) (t : ListTree X) : ListTree X :=
  WType.mk (Sum.inr x) (fun _ => t)

def encodeList {X : Type u} : List X → ListTree X
  | [] => nilW
  | x :: xs => consW x (encodeList xs)

def decodeList {X : Type u} : ListTree X → List X
  | .mk (.inl _) _ => []
  | .mk (.inr x) f => x :: decodeList (f ())

theorem encodeList_nil {X : Type u} : encodeList ([] : List X) = nilW := by
  rfl

theorem encodeList_cons {X : Type u} (x : X) (xs : List X) :
    encodeList (x :: xs) = consW x (encodeList xs) := by
  rfl

theorem decodeList_nil {X : Type u} (f : Empty → ListTree X) :
    decodeList (WType.mk (Sum.inl ()) f) = [] := by
  rfl

theorem decodeList_cons {X : Type u} (x : X) (f : Unit → ListTree X) :
    decodeList (WType.mk (Sum.inr x) f) = x :: decodeList (f ()) := by
  rfl

theorem decode_encodeList {X : Type u} (xs : List X) : decodeList (encodeList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: decodeList (encodeList xs) = x :: xs
    exact congrArg (List.cons x) ih

theorem encode_decodeList {X : Type u} (t : ListTree X) : encodeList (decodeList t) = t := by
  induction t with
  | mk a f ih =>
    cases a with
    | inl u =>
      cases u
      change WType.mk (Sum.inl ()) Empty.elim = WType.mk (Sum.inl ()) f
      apply congrArg (WType.mk (β := ListArity X) (Sum.inl ()))
      funext b
      exact b.elim
    | inr x =>
      change WType.mk (Sum.inr x) (fun _ => encodeList (decodeList (f ()))) =
        WType.mk (Sum.inr x) f
      apply congrArg (WType.mk (β := ListArity X) (Sum.inr x))
      funext b
      cases b
      exact ih ()

def listAlgebra {X : Type u} {C : Type v} (c : X → C → C) (z : C) :
    (Σ a : Unit ⊕ X, ListArity X a → C) → C
  | ⟨.inl _, _⟩ => z
  | ⟨.inr x, r⟩ => c x (r ())

def listFold {X : Type u} {C : Type v} (c : X → C → C) (z : C) : ListTree X → C :=
  WType.elim C (listAlgebra c z)

theorem listFold_nil {X : Type u} {C : Type v} (c : X → C → C) (z : C) :
    listFold c z nilW = z := by
  rfl

theorem listFold_cons {X : Type u} {C : Type v} (c : X → C → C) (z : C)
    (x : X) (t : ListTree X) : listFold c z (consW x t) = c x (listFold c z t) := by
  rfl

theorem listFold_encode {X : Type u} {C : Type v} (c : X → C → C) (z : C) (xs : List X) :
    listFold c z (encodeList xs) = List.foldr c z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change c x (listFold c z (encodeList xs)) = c x (List.foldr c z xs)
    exact congrArg (c x) ih

theorem listFold_decode {X : Type u} {C : Type v} (c : X → C → C) (z : C) (t : ListTree X) :
    listFold c z t = List.foldr c z (decodeList t) := by
  calc
    listFold c z t = listFold c z (encodeList (decodeList t)) :=
      congrArg (listFold c z) (encode_decodeList t).symm
    _ = List.foldr c z (decodeList t) := listFold_encode c z (decodeList t)

def lengthW {X : Type u} : ListTree X → Nat := listFold (fun _ n => n + 1) 0

theorem lengthW_decode {X : Type u} (t : ListTree X) :
    lengthW t = (decodeList t).length := by
  calc
    lengthW t = List.foldr (fun (_ : X) n => n + 1) 0 (decodeList t) :=
      listFold_decode _ _ _
    _ = (decodeList t).length := by
      simpa only [Nat.zero_add, Nat.one_mul] using
        (List.foldr_add_const (l := decodeList t) (a := 1) (b := 0))

theorem lengthW_encode {X : Type u} (xs : List X) :
    lengthW (encodeList xs) = xs.length := by
  rw [lengthW_decode, decode_encodeList]

def mapW {X : Type u} {Y : Type v} (f : X → Y) : ListTree X → ListTree Y :=
  listFold (fun x r => consW (f x) r) nilW

theorem mapW_nil {X : Type u} {Y : Type v} (f : X → Y) :
    mapW f nilW = nilW := by
  rfl

theorem mapW_cons {X : Type u} {Y : Type v} (f : X → Y) (x : X) (t : ListTree X) :
    mapW f (consW x t) = consW (f x) (mapW f t) := by
  rfl

theorem mapW_encode {X : Type u} {Y : Type v} (f : X → Y) (xs : List X) :
    mapW f (encodeList xs) = encodeList (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change consW (f x) (mapW f (encodeList xs)) = consW (f x) (encodeList (xs.map f))
    exact congrArg (consW (f x)) ih

theorem mapW_decode {X : Type u} {Y : Type v} (f : X → Y) (t : ListTree X) :
    decodeList (mapW f t) = (decodeList t).map f := by
  calc
    decodeList (mapW f t) = decodeList (mapW f (encodeList (decodeList t))) :=
      congrArg (fun q => decodeList (mapW f q)) (encode_decodeList t).symm
    _ = decodeList (encodeList ((decodeList t).map f)) :=
      congrArg decodeList (mapW_encode f (decodeList t))
    _ = (decodeList t).map f := decode_encodeList _

theorem empty_alphabet_eq_nil (t : ListTree Empty) : t = nilW := by
  cases t with
  | mk a f =>
    cases a with
    | inl u =>
      cases u
      change WType.mk (Sum.inl ()) f = WType.mk (Sum.inl ()) Empty.elim
      apply congrArg (WType.mk (β := ListArity Empty) (Sum.inl ()))
      funext b
      exact b.elim
    | inr x => exact x.elim

end Lemmatheca.TypeTheory.WData
