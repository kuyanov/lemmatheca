import Lemmatheca.PropositionsAsTypesForImplicationalLogic.Correspondence
import Lemmatheca.CompleteDevelopmentsAndBetaConfluenceForSimplyTypedLambdaTerms.Confluence

namespace Lemmatheca.TypeTheory.STLC.Church

open Implicational

def iterateRaw (f x : Raw) : Nat → Raw
  | 0 => x
  | n + 1 => .app f (iterateRaw f x n)

def iterateData {Γ : Ctx} {A : Ty} (f : Deduction Γ (.arrow A A))
    (x : Deduction Γ A) : Nat → Deduction Γ A
  | 0 => x
  | n + 1 => .elim f (iterateData f x n)

def numeralTy (A : Ty) : Ty := .arrow (.arrow A A) (.arrow A A)

def numeral (A : Ty) (n : Nat) : Raw :=
  .lam (.arrow A A) (.lam A (iterateRaw (.var 1) (.var 0) n))

def numeralData (Γ : Ctx) (A : Ty) (n : Nat) : Deduction Γ (numeralTy A) :=
  .intro (.intro (iterateData (.hyp 1 rfl) (.hyp 0 rfl) n))

theorem iterateData_readback {Γ : Ctx} {A : Ty} (f : Deduction Γ (.arrow A A))
    (x : Deduction Γ A) (n : Nat) :
    readback (iterateData f x n) = iterateRaw (readback f) (readback x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Raw.app (readback f)) ih

theorem numeralData_readback (Γ : Ctx) (A : Ty) (n : Nat) :
    readback (numeralData Γ A n) = numeral A n := by
  simp only [numeralData, numeral, readback, iterateData_readback]

theorem numeral_typing (Γ : Ctx) (A : Ty) (n : Nat) :
    HasType Γ (numeral A n) (numeralTy A) := by
  rw [← numeralData_readback Γ A n]
  exact readback_typing (numeralData Γ A n)

theorem numeral_closed (A : Ty) (n : Nat) : Closed (numeral A n) := by
  exact (numeral_typing [] A n).closed

theorem rename_iterateRaw (r : Ren) (f x : Raw) (n : Nat) :
    rename r (iterateRaw f x n) = iterateRaw (rename r f) (rename r x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Raw.app (rename r f)) ih

theorem subst_iterateRaw (σ : Sub) (f x : Raw) (n : Nat) :
    subst σ (iterateRaw f x n) = iterateRaw (subst σ f) (subst σ x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Raw.app (subst σ f)) ih

theorem iterateRaw_add (f x : Raw) (m n : Nat) :
    iterateRaw f (iterateRaw f x n) m = iterateRaw f x (m + n) := by
  induction m with
  | zero => simp only [iterateRaw, Nat.zero_add]
  | succ m ih => simpa only [iterateRaw, Nat.succ_add] using congrArg (Raw.app f) ih

theorem rename_numeral (r : Ren) (A : Ty) (n : Nat) :
    rename r (numeral A n) = numeral A n := by
  exact rename_closed (numeral_closed A n) r

theorem subst_numeral (σ : Sub) (A : Ty) (n : Nat) :
    subst σ (numeral A n) = numeral A n := by
  simp only [numeral, subst, subst_iterateRaw, liftSub, weaken, rename]

def successor (A : Ty) : Raw :=
  .lam (numeralTy A) (.lam (.arrow A A) (.lam A
    (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))

def addition (A : Ty) : Raw :=
  .lam (numeralTy A) (.lam (numeralTy A) (.lam (.arrow A A) (.lam A
    (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))

def multiplication (A : Ty) : Raw :=
  .lam (numeralTy A) (.lam (numeralTy A) (.lam (.arrow A A) (.lam A
    (.app (.app (.var 3) (.app (.var 2) (.var 1))) (.var 0)))))

def successorData (Γ : Ctx) (A : Ty) : Deduction Γ (.arrow (numeralTy A) (numeralTy A)) :=
  .intro (.intro (.intro
    (.elim (.hyp 1 rfl) (.elim (.elim (.hyp 2 rfl) (.hyp 1 rfl)) (.hyp 0 rfl)))))

def additionData (Γ : Ctx) (A : Ty) :
    Deduction Γ (.arrow (numeralTy A) (.arrow (numeralTy A) (numeralTy A))) :=
  .intro (.intro (.intro (.intro
    (.elim (.elim (.hyp 3 rfl) (.hyp 1 rfl))
      (.elim (.elim (.hyp 2 rfl) (.hyp 1 rfl)) (.hyp 0 rfl))))))

def multiplicationData (Γ : Ctx) (A : Ty) :
    Deduction Γ (.arrow (numeralTy A) (.arrow (numeralTy A) (numeralTy A))) :=
  .intro (.intro (.intro (.intro
    (.elim (.elim (.hyp 3 rfl) (.elim (.hyp 2 rfl) (.hyp 1 rfl))) (.hyp 0 rfl)))))

theorem successorData_readback (Γ : Ctx) (A : Ty) :
    readback (successorData Γ A) = successor A := by
  rfl

theorem additionData_readback (Γ : Ctx) (A : Ty) :
    readback (additionData Γ A) = addition A := by
  rfl

theorem multiplicationData_readback (Γ : Ctx) (A : Ty) :
    readback (multiplicationData Γ A) = multiplication A := by
  rfl

theorem successor_typing (Γ : Ctx) (A : Ty) :
    HasType Γ (successor A) (.arrow (numeralTy A) (numeralTy A)) := by
  rw [← successorData_readback Γ A]
  exact readback_typing (successorData Γ A)

theorem addition_typing (Γ : Ctx) (A : Ty) :
    HasType Γ (addition A) (.arrow (numeralTy A) (.arrow (numeralTy A) (numeralTy A))) := by
  rw [← additionData_readback Γ A]
  exact readback_typing (additionData Γ A)

theorem multiplication_typing (Γ : Ctx) (A : Ty) :
    HasType Γ (multiplication A) (.arrow (numeralTy A) (.arrow (numeralTy A) (numeralTy A))) := by
  rw [← multiplicationData_readback Γ A]
  exact readback_typing (multiplicationData Γ A)

theorem arithmetic_closed (A : Ty) :
    Closed (successor A) ∧ Closed (addition A) ∧ Closed (multiplication A) := by
  exact ⟨(successor_typing [] A).closed, (addition_typing [] A).closed,
    (multiplication_typing [] A).closed⟩

theorem iteration_body_normal (n : Nat) : BetaNormal (iterateRaw (.var 1) (.var 0) n) := by
  induction n with
  | zero => exact BetaNormal.var 0
  | succ n ih =>
    apply (BetaNormal.app_iff _ _).mpr
    exact ⟨BetaNormal.var 1, ih, by intro A b h; cases h⟩

theorem numeral_normal (A : Ty) (n : Nat) : BetaNormal (numeral A n) := by
  exact (BetaNormal.lam_iff _ _).mpr ((BetaNormal.lam_iff _ _).mpr (iteration_body_normal n))

theorem numeral_injective (A : Ty) : Function.Injective (numeral A) := by
  have hbody : ∀ m n : Nat,
      iterateRaw (.var 1) (.var 0) m = iterateRaw (.var 1) (.var 0) n → m = n := by
    intro m
    induction m with
    | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n => cases h
    | succ m ih =>
      intro n h
      cases n with
      | zero => cases h
      | succ n => exact congrArg Nat.succ (ih n (Raw.app.inj h).2)
  intro m n h
  exact hbody m n (Raw.lam.inj (Raw.lam.inj h).2).2

theorem numeral_conversion_iff (A : Ty) (m n : Nat) :
    BetaConv (numeral A m) (numeral A n) ↔ m = n := by
  constructor
  · intro h
    exact numeral_injective A ((betaNormal_conv_iff_eq (numeral_normal A m) (numeral_normal A n)).mp h)
  · rintro rfl
    exact Relation.EqvGen.refl _

end Lemmatheca.TypeTheory.STLC.Church
