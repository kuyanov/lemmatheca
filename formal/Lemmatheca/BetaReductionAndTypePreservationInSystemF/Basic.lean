import Lemmatheca.TypeSubstitutionInSystemFTerms.Basic
import Mathlib.Logic.Relation

/-! Full raw System F beta reduction has two roots and five term positions.
The existing body-first opening operations specify both contracta. -/
namespace Lemmatheca.TypeTheory.SystemF

inductive Beta : Raw → Raw → Prop where
  | termBeta {A : Ty} {t a : Raw} :
      Beta (.app (.lam A t) a) (Raw.subst0 t a)
  | typeBeta {t : Raw} {U : Ty} :
      Beta (.typeApp (.typeLam t) U) (Raw.typeSubst0 t U)
  | lam {A : Ty} {t t' : Raw} :
      Beta t t' → Beta (.lam A t) (.lam A t')
  | appL {f f' a : Raw} :
      Beta f f' → Beta (.app f a) (.app f' a)
  | appR {f a a' : Raw} :
      Beta a a' → Beta (.app f a) (.app f a')
  | typeLam {t t' : Raw} :
      Beta t t' → Beta (.typeLam t) (.typeLam t')
  | typeApp {t t' : Raw} {U : Ty} :
      Beta t t' → Beta (.typeApp t U) (.typeApp t' U)

namespace HasType

theorem term_beta {n : Nat} {Γ : Ctx} {A C : Ty} {t a : Raw}
    (ht : HasType n Γ (.app (.lam A t) a) C) :
    HasType n Γ (Raw.subst0 t a) C := by
  cases ht with
  | app hf ha =>
    cases hf with
    | lam _ hb => exact hb.subst0 ha

theorem type_beta {n : Nat} {Γ : Ctx} {C : Ty} {t : Raw} {U : Ty}
    (ht : HasType n Γ (.typeApp (.typeLam t) U) C) :
    HasType n Γ (Raw.typeSubst0 t U) C := by
  cases ht with
  | typeApp hf hU =>
    cases hf with
    | typeLam hb => exact hb.typeSubst0 hU

end HasType

namespace Beta

theorem not_var (i : Nat) (t : Raw) : ¬ Beta (.var i) t := by
  intro h
  cases h

theorem preserves_scope {n k : Nat} {s t : Raw}
    (h : Beta s t) (hs : RawScoped n k s) : RawScoped n k t := by
  induction h generalizing n k with
  | termBeta => exact hs.1.2.subst0 hs.2
  | typeBeta => exact hs.1.typeSubst0 hs.2
  | lam _ ih => exact ⟨hs.1, ih hs.2⟩
  | appL _ ih => exact ⟨ih hs.1, hs.2⟩
  | appR _ ih => exact ⟨hs.1, ih hs.2⟩
  | typeLam _ ih => exact ih hs
  | typeApp _ ih => exact ⟨ih hs.1, hs.2⟩

theorem preserves_type {n : Nat} {Γ : Ctx} {s t : Raw} {A : Ty}
    (h : Beta s t) (hs : HasType n Γ s A) : HasType n Γ t A := by
  induction h generalizing n Γ A with
  | termBeta => exact hs.term_beta
  | typeBeta => exact hs.type_beta
  | lam _ ih =>
    cases hs with
    | lam hA ht => exact HasType.lam hA (ih ht)
  | appL _ ih =>
    cases hs with
    | app hf ha => exact HasType.app (ih hf) ha
  | appR _ ih =>
    cases hs with
    | app hf ha => exact HasType.app hf (ih ha)
  | typeLam _ ih =>
    cases hs with
    | typeLam ht => exact HasType.typeLam (ih ht)
  | typeApp _ ih =>
    cases hs with
    | typeApp ht hU => exact HasType.typeApp (ih ht) hU

/-- Finite reduction uses the native reflexive-transitive closure directly. -/
theorem preserves_scope_star {n k : Nat} {s t : Raw}
    (h : Relation.ReflTransGen Beta s t) (hs : RawScoped n k s) :
    RawScoped n k t := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact hstep.preserves_scope ih

theorem preserves_type_star {n : Nat} {Γ : Ctx} {s t : Raw} {A : Ty}
    (h : Relation.ReflTransGen Beta s t) (hs : HasType n Γ s A) :
    HasType n Γ t A := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact hstep.preserves_type ih

end Beta

end Lemmatheca.TypeTheory.SystemF
