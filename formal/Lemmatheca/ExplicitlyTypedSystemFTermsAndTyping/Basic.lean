import Lemmatheca.CaptureAvoidingTypeSubstitutionInSystemF.Basic

/-! Explicit System F terms have independent term and type positions. -/
namespace Lemmatheca.TypeTheory.SystemF

inductive Raw where
  | var : Nat → Raw
  | lam : Ty → Raw → Raw
  | app : Raw → Raw → Raw
  | typeLam : Raw → Raw
  | typeApp : Raw → Ty → Raw
  deriving DecidableEq, Repr

abbrev Ctx := List Ty

/-- Every stored assumption type must use the available type prefix. -/
def WF : Nat → Ctx → Prop
  | _, [] => True
  | n, A :: Γ => Scoped n A ∧ WF n Γ

/-- Type arity comes first; term arity comes second. -/
def RawScoped : Nat → Nat → Raw → Prop
  | _, k, .var i => i < k
  | n, k, .lam A t => Scoped n A ∧ RawScoped n (k + 1) t
  | n, k, .app f a => RawScoped n k f ∧ RawScoped n k a
  | n, k, .typeLam t => RawScoped (n + 1) k t
  | n, k, .typeApp t U => RawScoped n k t ∧ Scoped n U

namespace WF

theorem lookup_scoped {n : Nat} {Γ : Ctx} {i : Nat} {A : Ty}
    (hΓ : WF n Γ) (h : Γ[i]? = some A) : Scoped n A := by
  induction Γ generalizing i with
  | nil => cases h
  | cons B Γ ih =>
    cases i with
    | zero => exact Option.some.inj h ▸ hΓ.1
    | succ i => exact ih hΓ.2 h

theorem weaken_iff (n : Nat) (Γ : Ctx) :
    WF (n + 1) (Γ.map Ty.weaken) ↔ WF n Γ := by
  induction Γ with
  | nil => simp only [List.map_nil, WF]
  | cons A Γ ih =>
    simp only [List.map_cons, WF, Ty.scoped_weaken_iff, ih]

end WF

/-- Exactly five primitive rules, with explicit annotation and argument scope. -/
inductive HasType : Nat → Ctx → Raw → Ty → Prop where
  | var {n : Nat} {Γ : Ctx} {i : Nat} {A : Ty} :
      WF n Γ → Γ[i]? = some A → HasType n Γ (.var i) A
  | lam {n : Nat} {Γ : Ctx} {A B : Ty} {t : Raw} :
      Scoped n A → HasType n (A :: Γ) t B → HasType n Γ (.lam A t) (.arr A B)
  | app {n : Nat} {Γ : Ctx} {A B : Ty} {f a : Raw} :
      HasType n Γ f (.arr A B) → HasType n Γ a A → HasType n Γ (.app f a) B
  | typeLam {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty} :
      HasType (n + 1) (Γ.map Ty.weaken) t A → HasType n Γ (.typeLam t) (.all A)
  | typeApp {n : Nat} {Γ : Ctx} {t : Raw} {A U : Ty} :
      HasType n Γ t (.all A) → Scoped n U → HasType n Γ (.typeApp t U) (Ty.subst0 A U)

namespace HasType

theorem var_iff (n : Nat) (Γ : Ctx) (i : Nat) (A : Ty) :
    HasType n Γ (.var i) A ↔ WF n Γ ∧ Γ[i]? = some A := by
  constructor
  · intro h
    cases h with
    | var hΓ hi => exact ⟨hΓ, hi⟩
  · rintro ⟨hΓ, hi⟩
    exact HasType.var hΓ hi

theorem lam_iff (n : Nat) (Γ : Ctx) (A C : Ty) (t : Raw) :
    HasType n Γ (.lam A t) C ↔
      ∃ B, C = .arr A B ∧ Scoped n A ∧ HasType n (A :: Γ) t B := by
  constructor
  · intro h
    cases h with
    | lam hA ht => exact ⟨_, rfl, hA, ht⟩
  · rintro ⟨B, rfl, hA, ht⟩
    exact HasType.lam hA ht

theorem app_iff (n : Nat) (Γ : Ctx) (f a : Raw) (C : Ty) :
    HasType n Γ (.app f a) C ↔
      ∃ A, HasType n Γ f (.arr A C) ∧ HasType n Γ a A := by
  constructor
  · intro h
    cases h with
    | app hf ha => exact ⟨_, hf, ha⟩
  · rintro ⟨A, hf, ha⟩
    exact HasType.app hf ha

theorem typeLam_iff (n : Nat) (Γ : Ctx) (t : Raw) (C : Ty) :
    HasType n Γ (.typeLam t) C ↔
      ∃ A, C = .all A ∧ HasType (n + 1) (Γ.map Ty.weaken) t A := by
  constructor
  · intro h
    cases h with
    | typeLam ht => exact ⟨_, rfl, ht⟩
  · rintro ⟨A, rfl, ht⟩
    exact HasType.typeLam ht

theorem typeApp_iff (n : Nat) (Γ : Ctx) (t : Raw) (U C : Ty) :
    HasType n Γ (.typeApp t U) C ↔
      Scoped n U ∧ ∃ A, HasType n Γ t (.all A) ∧ C = Ty.subst0 A U := by
  constructor
  · intro h
    cases h with
    | typeApp ht hU => exact ⟨hU, _, ht, rfl⟩
  · rintro ⟨hU, A, ht, rfl⟩
    exact HasType.typeApp ht hU

theorem contextWF {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType n Γ t A) : WF n Γ := by
  induction h with
  | var hΓ _ => exact hΓ
  | lam _ _ ih => exact ih.2
  | app _ _ ihf _ => exact ihf
  | @typeLam n Γ _ _ _ ih => exact (WF.weaken_iff n Γ).mp ih
  | typeApp _ _ ih => exact ih

theorem typeScoped {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType n Γ t A) : Scoped n A := by
  induction h with
  | var hΓ hi => exact WF.lookup_scoped hΓ hi
  | lam hA _ ih => exact ⟨hA, ih⟩
  | app _ _ ihf _ => exact ihf.2
  | typeLam _ ih => exact ih
  | typeApp _ hU ih => exact Ty.subst0_scoped ih hU

theorem toRawScoped {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType n Γ t A) : RawScoped n Γ.length t := by
  induction h with
  | var _ hi => exact (List.getElem?_eq_some_iff.mp hi).1
  | lam hA _ ih => exact ⟨hA, ih⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | typeLam _ ih => simpa only [RawScoped, List.length_map] using ih
  | typeApp _ hU ih => exact ⟨ih, hU⟩

theorem unique {n : Nat} {Γ : Ctx} {t : Raw} {A B : Ty}
    (hA : HasType n Γ t A) (hB : HasType n Γ t B) : A = B := by
  induction hA generalizing B with
  | var _ hi =>
    cases hB with
    | var _ hi' => exact Option.some.inj (hi.symm.trans hi')
  | lam _ _ ih =>
    cases hB with
    | lam _ hb => exact congrArg (Ty.arr _) (ih hb)
  | app _ _ ihf _ =>
    cases hB with
    | app hf _ => exact (Ty.arr.inj (ihf hf)).2
  | typeLam _ ih =>
    cases hB with
    | typeLam hb => exact congrArg Ty.all (ih hb)
  | typeApp _ _ ih =>
    cases hB with
    | typeApp hf _ => exact congrArg (fun A => Ty.subst0 A _) (Ty.all.inj (ih hf))

end HasType

end Lemmatheca.TypeTheory.SystemF
