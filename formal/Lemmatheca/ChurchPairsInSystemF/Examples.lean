import Lemmatheca.ChurchPairsInSystemF.Basic

namespace Lemmatheca.Entry.ChurchPairsInSystemF

open Lemmatheca.TypeTheory.SystemF

/-- The two components are ambient variables, in the original order [B,A]. -/
def openPair : Raw := Raw.pair (.var 0) (.var 1) (.var 1) (.var 0)

theorem open_components :
    HasType 2 [.var 1, .var 0] (.var 1) (.var 0) ∧
    HasType 2 [.var 1, .var 0] (.var 0) (.var 1) := by
  constructor
  · exact HasType.var (by simp [WF, Scoped]) rfl
  · exact HasType.var (by simp [WF, Scoped]) rfl

theorem openPair_tree :
    openPair = .typeLam (.lam (.arr (.var 1) (.arr (.var 2) (.var 0)))
      (.app (.app (.var 0) (.var 2)) (.var 1))) := by
  rfl

/-- Omitting both term weakenings makes every component refer to the handler. -/
def termCaptureBad : Raw :=
  .typeLam (.lam (Ty.pairHandler (.var 0) (.var 0))
    (.app (.app (.var 0) (.var 0)) (.var 0)))

theorem termCapture_good_tree :
    Raw.pair (.var 0) (.var 0) (.var 0) (.var 0) =
      .typeLam (.lam (Ty.pairHandler (.var 0) (.var 0))
        (.app (.app (.var 0) (.var 1)) (.var 1))) := by
  rfl

theorem termCaptureBad_scoped : RawScoped 1 1 termCaptureBad := by
  simp [termCaptureBad, RawScoped, Ty.pairHandler, Ty.weaken, Ty.rename, Scoped]

theorem termCaptureBad_not_typed :
    ¬ HasType 1 [.var 0] termCaptureBad (Ty.pair (.var 0) (.var 0)) := by
  intro h
  cases h with
  | typeLam h =>
    cases h with
    | lam _ h =>
      cases h with
      | app hf _ =>
        cases hf with
        | app hh ha =>
          cases hh with
          | var _ hl =>
            cases hl
            cases ha with
            | var _ hl => cases hl

/-- The unlifted identity annotation refers to the new result type. -/
def typeCaptureBad : Raw :=
  let D := Ty.arr (.var 0) (.var 0)
  let i := Raw.lam (.var 0) (.var 0)
  .typeLam (.lam (Ty.pairHandler D D) (.app (.app (.var 0) i) i))

theorem free_identity_typed :
    HasType 1 [] (.lam (.var 0) (.var 0)) (.arr (.var 0) (.var 0)) := by
  exact HasType.lam (by simp [Scoped]) (HasType.var (by simp [WF, Scoped]) rfl)

theorem typeCapture_good_tree :
    Raw.pair (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))
      (.lam (.var 0) (.var 0)) (.lam (.var 0) (.var 0)) =
      .typeLam (.lam (Ty.pairHandler (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
        (.app (.app (.var 0) (.lam (.var 1) (.var 0)))
          (.lam (.var 1) (.var 0)))) := by
  rfl

theorem typeCaptureBad_scoped : RawScoped 1 0 typeCaptureBad := by
  simp [typeCaptureBad, RawScoped, Ty.pairHandler, Ty.weaken, Ty.rename, Scoped]

theorem typeCaptureBad_not_typed :
    ¬ HasType 1 [] typeCaptureBad
      (Ty.pair (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) := by
  intro h
  cases h with
  | typeLam h =>
    cases h with
    | lam _ h =>
      cases h with
      | app hf _ =>
        cases hf with
        | app hh ha =>
          cases hh with
          | var _ hl =>
            cases hl
            cases ha

/-- The explicitly supplied three components have right-nested grouping. -/
def nestedPair (A B C : Ty) (a b c : Raw) : Raw :=
  Raw.pair A (Ty.pair B C) a (Raw.pair B C b c)

theorem nestedPair_typing {n : Nat} {Γ : Ctx} {A B C : Ty} {a b c : Raw}
    (ha : HasType n Γ a A) (hb : HasType n Γ b B) (hc : HasType n Γ c C) :
    HasType n Γ (nestedPair A B C a b c) (Ty.pair A (Ty.pair B C)) := by
  exact HasType.pair ha (HasType.pair hb hc)

theorem nested_first (A B C : Ty) (a b c : Raw) :
    Relation.ReflTransGen Beta (Raw.fst A (Ty.pair B C) (nestedPair A B C a b c)) a := by
  exact Beta.fst_pair A (Ty.pair B C) a (Raw.pair B C b c)

theorem nested_middle (A B C : Ty) (a b c : Raw) :
    Relation.ReflTransGen Beta
      (Raw.fst B C (Raw.snd A (Ty.pair B C) (nestedPair A B C a b c))) b := by
  have ho := Beta.snd_pair A (Ty.pair B C) a (Raw.pair B C b c)
  have hl := Relation.ReflTransGen.lift (Raw.fst B C)
    (fun _ _ h => Beta.appL (Beta.typeApp h)) _ _ ho
  exact hl.trans (Beta.fst_pair B C b c)

theorem nested_last (A B C : Ty) (a b c : Raw) :
    Relation.ReflTransGen Beta
      (Raw.snd B C (Raw.snd A (Ty.pair B C) (nestedPair A B C a b c))) c := by
  have ho := Beta.snd_pair A (Ty.pair B C) a (Raw.pair B C b c)
  have hl := Relation.ReflTransGen.lift (Raw.snd B C)
    (fun _ _ h => Beta.appL (Beta.typeApp h)) _ _ ho
  exact hl.trans (Beta.snd_pair B C b c)

def middleSelector (A B C : Ty) : Raw :=
  .lam A (.lam (Ty.pair B C) (Raw.fst B C (.var 0)))

theorem middleSelector_typing {n : Nat} {Γ : Ctx} {A B C : Ty}
    (hΓ : WF n Γ) (hA : Scoped n A) (hB : Scoped n B) (hC : Scoped n C) :
    HasType n Γ (middleSelector A B C) (.arr A (.arr (Ty.pair B C) B)) := by
  have hQ := (Ty.pair_scoped_iff n B C).mpr ⟨hB, hC⟩
  apply HasType.lam hA
  apply HasType.lam hQ
  apply HasType.fst
  exact HasType.var ⟨hQ, hA, hΓ⟩ rfl

theorem middleSelector_computation (A B C : Ty) (a b c : Raw) :
    Relation.ReflTransGen Beta
      (.app (.typeApp (nestedPair A B C a b c) B) (middleSelector A B C)) b := by
  let q := Raw.pair B C b c
  have ho := Beta.pair_apply A (Ty.pair B C) B a q (middleSelector A B C)
  have h₃ : Beta (.app (.app (middleSelector A B C) a) q)
      (.app (.lam (Ty.pair B C) (Raw.fst B C (.var 0))) q) :=
    Beta.appL (Beta.termBeta (A := A)
      (t := .lam (Ty.pair B C) (Raw.fst B C (.var 0))) (a := a))
  have h₄ : Beta (.app (.lam (Ty.pair B C) (Raw.fst B C (.var 0))) q)
      (Raw.fst B C q) := Beta.termBeta
  exact ((ho.tail h₃).tail h₄).trans (Beta.fst_pair B C b c)

end Lemmatheca.Entry.ChurchPairsInSystemF
