import Lemmatheca.WellFoundedTreeTypes.Trees

/-! The source-exact Boolean Empty/Unit signature and its native Nat codecs. -/

universe u

namespace Lemmatheca.TypeTheory.WData

def NatArity : Bool → Type
  | false => Empty
  | true => Unit

abbrev NatTree := WType NatArity

def zeroW : NatTree := WType.mk false Empty.elim

def succW (t : NatTree) : NatTree := WType.mk true (fun _ => t)

def encodeNat : Nat → NatTree
  | 0 => zeroW
  | n + 1 => succW (encodeNat n)

def decodeNat : NatTree → Nat
  | .mk false _ => 0
  | .mk true f => decodeNat (f ()) + 1

theorem encodeNat_zero : encodeNat 0 = zeroW := by
  rfl

theorem encodeNat_succ (n : Nat) : encodeNat (n + 1) = succW (encodeNat n) := by
  rfl

theorem decodeNat_false (f : Empty → NatTree) : decodeNat (WType.mk false f) = 0 := by
  rfl

theorem decodeNat_true (f : Unit → NatTree) :
    decodeNat (WType.mk true f) = decodeNat (f ()) + 1 := by
  rfl

theorem decode_encodeNat (n : Nat) : decodeNat (encodeNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change decodeNat (encodeNat n) + 1 = n + 1
    exact congrArg (fun k => k + 1) ih

theorem encode_decodeNat (t : NatTree) : encodeNat (decodeNat t) = t := by
  induction t with
  | mk a f ih =>
    cases a with
    | false =>
      change WType.mk false Empty.elim = WType.mk false f
      apply congrArg (WType.mk (β := NatArity) false)
      funext b
      exact b.elim
    | true =>
      change WType.mk true (fun _ => encodeNat (decodeNat (f ()))) = WType.mk true f
      apply congrArg (WType.mk (β := NatArity) true)
      funext b
      cases b
      exact ih ()

def natRecW {C : Type u} (z : C) (s : Nat → C → C) : NatTree → C
  | .mk false _ => z
  | .mk true f => s (decodeNat (f ())) (natRecW z s (f ()))

theorem natRecW_false {C : Type u} (z : C) (s : Nat → C → C) (f : Empty → NatTree) :
    natRecW z s (WType.mk false f) = z := by
  rfl

theorem natRecW_true {C : Type u} (z : C) (s : Nat → C → C) (f : Unit → NatTree) :
    natRecW z s (WType.mk true f) = s (decodeNat (f ())) (natRecW z s (f ())) := by
  rfl

theorem natRecW_encode {C : Type u} (z : C) (s : Nat → C → C) (n : Nat) :
    natRecW z s (encodeNat n) = Nat.rec z s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change s (decodeNat (encodeNat n)) (natRecW z s (encodeNat n)) = s n (Nat.rec z s n)
    rw [decode_encodeNat, ih]

theorem natRecW_decode {C : Type u} (z : C) (s : Nat → C → C) (t : NatTree) :
    natRecW z s t = Nat.rec z s (decodeNat t) := by
  calc
    natRecW z s t = natRecW z s (encodeNat (decodeNat t)) :=
      congrArg (natRecW z s) (encode_decodeNat t).symm
    _ = Nat.rec z s (decodeNat t) := natRecW_encode z s (decodeNat t)

end Lemmatheca.TypeTheory.WData
