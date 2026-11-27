import Lemmatheca.BetaReductionAndTypePreservationInSystemF.Basic

/-! Church pairs use the fresh result position and protect both sorts of free reference. -/
namespace Lemmatheca.TypeTheory.SystemF

namespace Ty

/-- The body of a pair's handler, beneath its fresh result-type binder. -/
def pairHandler (A B : Ty) : Ty :=
  .arr (weaken A) (.arr (weaken B) (.var 0))

/-- The encoded pair type, with ambient components lifted past its result binder. -/
def pair (A B : Ty) : Ty := .all (.arr (pairHandler A B) (.var 0))

theorem pair_scoped_iff (n : Nat) (A B : Ty) :
    Scoped n (pair A B) ↔ Scoped n A ∧ Scoped n B := by
  change ((Scoped (n + 1) (weaken A) ∧
    (Scoped (n + 1) (weaken B) ∧ 0 < n + 1)) ∧ 0 < n + 1) ↔ _
  simp only [scoped_weaken_iff, Nat.zero_lt_succ, and_true]

theorem pairHandler_subst0 (A B C : Ty) :
    subst0 (pairHandler A B) C = .arr A (.arr B C) := by
  change Ty.arr (subst0 (weaken A) C) (.arr (subst0 (weaken B) C) C) = _
  rw [subst0_weaken, subst0_weaken]

theorem pair_body_subst0 (A B C : Ty) :
    subst0 (.arr (pairHandler A B) (.var 0)) C =
      .arr (.arr A (.arr B C)) C := by
  change Ty.arr (subst0 (pairHandler A B) C) C = _
  rw [pairHandler_subst0]

end Ty

namespace Raw

/-- Type weakening precedes term weakening for each complete supplied component. -/
def pair (A B : Ty) (a b : Raw) : Raw :=
  .typeLam (.lam (Ty.pairHandler A B)
    (.app (.app (.var 0) (weaken (typeWeaken a))) (weaken (typeWeaken b))))

def pairLeft (A B : Ty) : Raw := .lam A (.lam B (.var 1))

def pairRight (A B : Ty) : Raw := .lam A (.lam B (.var 0))

def fst (A B : Ty) (p : Raw) : Raw := .app (.typeApp p A) (pairLeft A B)

def snd (A B : Ty) (p : Raw) : Raw := .app (.typeApp p B) (pairRight A B)

def reconstruct (A B : Ty) (p : Raw) : Raw := pair A B (fst A B p) (snd A B p)

theorem reconstruct_var_ne (A B : Ty) : reconstruct A B (.var 0) ≠ .var 0 := by
  intro h
  cases h

end Raw

namespace HasType

theorem pair {n : Nat} {Γ : Ctx} {A B : Ty} {a b : Raw}
    (ha : HasType n Γ a A) (hb : HasType n Γ b B) :
    HasType n Γ (Raw.pair A B a b) (Ty.pair A B) := by
  have hWA := (Ty.scoped_weaken_iff n A).mpr ha.typeScoped
  have hWB := (Ty.scoped_weaken_iff n B).mpr hb.typeScoped
  have hH : Scoped (n + 1) (Ty.pairHandler A B) :=
    ⟨hWA, hWB, Nat.zero_lt_succ n⟩
  apply HasType.typeLam
  apply HasType.lam hH
  have hΓ : WF (n + 1) (Γ.map Ty.weaken) :=
    (WF.weaken_iff n Γ).mpr ha.contextWF
  have hh : HasType (n + 1) (Ty.pairHandler A B :: Γ.map Ty.weaken)
      (.var 0) (Ty.pairHandler A B) := HasType.var ⟨hH, hΓ⟩ rfl
  exact HasType.app (HasType.app hh (ha.typeWeaken.weaken hH))
    (hb.typeWeaken.weaken hH)

theorem pairLeft {n : Nat} {Γ : Ctx} {A B : Ty}
    (hΓ : WF n Γ) (hA : Scoped n A) (hB : Scoped n B) :
    HasType n Γ (Raw.pairLeft A B) (.arr A (.arr B A)) := by
  exact HasType.lam hA (HasType.lam hB (HasType.var ⟨hB, hA, hΓ⟩ rfl))

theorem pairRight {n : Nat} {Γ : Ctx} {A B : Ty}
    (hΓ : WF n Γ) (hA : Scoped n A) (hB : Scoped n B) :
    HasType n Γ (Raw.pairRight A B) (.arr A (.arr B B)) := by
  exact HasType.lam hA (HasType.lam hB (HasType.var ⟨hB, hA, hΓ⟩ rfl))

theorem fst {n : Nat} {Γ : Ctx} {A B : Ty} {p : Raw}
    (hp : HasType n Γ p (Ty.pair A B)) :
    HasType n Γ (Raw.fst A B p) A := by
  obtain ⟨hA, hB⟩ := (Ty.pair_scoped_iff n A B).mp hp.typeScoped
  have hh := HasType.typeApp (A := .arr (Ty.pairHandler A B) (.var 0)) hp hA
  rw [Ty.pair_body_subst0] at hh
  exact HasType.app hh (HasType.pairLeft hp.contextWF hA hB)

theorem snd {n : Nat} {Γ : Ctx} {A B : Ty} {p : Raw}
    (hp : HasType n Γ p (Ty.pair A B)) :
    HasType n Γ (Raw.snd A B p) B := by
  obtain ⟨hA, hB⟩ := (Ty.pair_scoped_iff n A B).mp hp.typeScoped
  have hh := HasType.typeApp (A := .arr (Ty.pairHandler A B) (.var 0)) hp hB
  rw [Ty.pair_body_subst0] at hh
  exact HasType.app hh (HasType.pairRight hp.contextWF hA hB)

end HasType

namespace Beta

/-- The first edge of the displayed handler computation, before appL lifts it. -/
theorem pair_typeApp (A B C : Ty) (a b : Raw) :
    Beta (.typeApp (Raw.pair A B a b) C)
      (.lam (.arr A (.arr B C))
        (.app (.app (.var 0) (Raw.weaken a)) (Raw.weaken b))) := by
  have hcancel (t : Raw) :
      Raw.typeSubst (Ty.singleSub C) (Raw.weaken (Raw.typeWeaken t)) =
        Raw.weaken t := by
    change Raw.typeSubst (Ty.singleSub C)
      (Raw.rename Nat.succ (Raw.typeWeaken t)) = _
    rw [Raw.typeSubst_rename]
    change Raw.weaken (Raw.typeSubst0 (Raw.typeWeaken t) C) = Raw.weaken t
    rw [Raw.typeSubst0_typeWeaken]
  have hopen :
      Raw.typeSubst0 (.lam (Ty.pairHandler A B)
        (.app (.app (.var 0) (Raw.weaken (Raw.typeWeaken a)))
          (Raw.weaken (Raw.typeWeaken b)))) C =
        .lam (.arr A (.arr B C))
          (.app (.app (.var 0) (Raw.weaken a)) (Raw.weaken b)) := by
    change Raw.lam (Ty.subst0 (Ty.pairHandler A B) C)
      (.app (.app (.var 0)
        (Raw.typeSubst (Ty.singleSub C) (Raw.weaken (Raw.typeWeaken a))))
        (Raw.typeSubst (Ty.singleSub C) (Raw.weaken (Raw.typeWeaken b)))) = _
    rw [Ty.pairHandler_subst0, hcancel, hcancel]
  simpa only [Raw.pair, hopen] using
    (Beta.typeBeta (t := .lam (Ty.pairHandler A B)
      (.app (.app (.var 0) (Raw.weaken (Raw.typeWeaken a)))
        (Raw.weaken (Raw.typeWeaken b)))) (U := C))

/-- The second edge of the displayed handler computation. -/
theorem pair_handler (A B C : Ty) (a b f : Raw) :
    Beta (.app (.lam (.arr A (.arr B C))
      (.app (.app (.var 0) (Raw.weaken a)) (Raw.weaken b))) f)
      (.app (.app f a) b) := by
  have hopen : Raw.subst0
      (.app (.app (.var 0) (Raw.weaken a)) (Raw.weaken b)) f =
      .app (.app f a) b := by
    change Raw.app (Raw.app f (Raw.subst0 (Raw.weaken a) f))
      (Raw.subst0 (Raw.weaken b) f) = _
    rw [Raw.subst0_weaken, Raw.subst0_weaken]
  simpa only [hopen] using
    (Beta.termBeta (A := .arr A (.arr B C))
      (t := .app (.app (.var 0) (Raw.weaken a)) (Raw.weaken b)) (a := f))

theorem pair_apply (A B C : Ty) (a b f : Raw) :
    Relation.ReflTransGen Beta (.app (.typeApp (Raw.pair A B a b) C) f)
      (.app (.app f a) b) := by
  exact (Relation.ReflTransGen.single (Beta.appL (pair_typeApp A B C a b))).tail
    (pair_handler A B C a b f)

theorem fst_pair (A B : Ty) (a b : Raw) :
    Relation.ReflTransGen Beta (Raw.fst A B (Raw.pair A B a b)) a := by
  have h₃ : Beta (.app (.app (Raw.pairLeft A B) a) b)
      (.app (.lam B (Raw.weaken a)) b) :=
    Beta.appL (Beta.termBeta (A := A) (t := .lam B (.var 1)) (a := a))
  have h₄ : Beta (.app (.lam B (Raw.weaken a)) b) a := by
    simpa only [Raw.subst0_weaken] using
      (Beta.termBeta (A := B) (t := Raw.weaken a) (a := b))
  exact ((pair_apply A B A a b (Raw.pairLeft A B)).tail h₃).tail h₄

theorem snd_pair (A B : Ty) (a b : Raw) :
    Relation.ReflTransGen Beta (Raw.snd A B (Raw.pair A B a b)) b := by
  have h₃ : Beta (.app (.app (Raw.pairRight A B) a) b)
      (.app (.lam B (.var 0)) b) :=
    Beta.appL (Beta.termBeta (A := A) (t := .lam B (.var 0)) (a := a))
  have h₄ : Beta (.app (.lam B (.var 0)) b) b := Beta.termBeta
  exact ((pair_apply A B B a b (Raw.pairRight A B)).tail h₃).tail h₄

theorem typeLam_target {u t : Raw} (h : Beta (.typeLam u) t) :
    ∃ v, t = .typeLam v := by
  cases h with
  | typeLam _ => exact ⟨_, rfl⟩

theorem typeLam_target_star {u t : Raw}
    (h : Relation.ReflTransGen Beta (.typeLam u) t) :
    ∃ v, t = .typeLam v := by
  induction h with
  | refl => exact ⟨u, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨v, rfl⟩ := ih
    exact hstep.typeLam_target

theorem not_reconstruct_var (A B : Ty) :
    ¬ Relation.ReflTransGen Beta (Raw.reconstruct A B (.var 0)) (.var 0) := by
  intro h
  obtain ⟨v, hv⟩ := typeLam_target_star h
  cases hv

end Beta

end Lemmatheca.TypeTheory.SystemF
