import Lemmatheca.SubstitutionAndSoundnessForSimplyTypedLambdaSemantics.Substitution
import Lemmatheca.CompleteDevelopmentsAndBetaConfluenceForSimplyTypedLambdaTerms.Confluence

universe u

namespace Lemmatheca.TypeTheory.STLC.Semantics.Substitution

open Implicational

theorem beta_target_data (M : Nat → Type u) {s t : Raw} (h : Beta s t)
    {Γ : Ctx} {A : Ty} (d : Deduction Γ A) (hd : readback d = s) :
    ∃ e : Deduction Γ A, readback e = t ∧ eval M d = eval M e := by
  induction h generalizing Γ A with
  | beta B b a =>
    cases d with
    | hyp i hi => cases hd
    | intro bD => cases hd
    | @elim Γ C A f aD =>
      cases f with
      | hyp i hi =>
        have hh := (Raw.app.inj hd).1
        cases hh
      | intro bD =>
        have hh := Raw.app.inj hd
        have hb := Raw.lam.inj hh.1
        cases hb.1
        refine ⟨substituteTop bD aD, ?_, ?_⟩
        · rw [substituteTop_readback, hb.2, hh.2]
        · funext η
          exact (eval_substituteTop M bD aD η).symm
      | elim f x =>
        have hh := (Raw.app.inj hd).1
        cases hh
  | @lam B b b' h ih =>
    cases d with
    | hyp i hi => cases hd
    | @intro Γ C D bD =>
      have hb := Raw.lam.inj hd
      cases hb.1
      obtain ⟨e, he, heval⟩ := ih bD hb.2
      refine ⟨.intro e, congrArg (Raw.lam _) he, ?_⟩
      funext η a
      exact congrFun heval (Env.cons a η)
    | elim f a => cases hd
  | @appLeft arg f f' h ih =>
    cases d with
    | hyp i hi => cases hd
    | intro b => cases hd
    | @elim Γ C A fD aD =>
      have hh := Raw.app.inj hd
      obtain ⟨e, he, heval⟩ := ih fD hh.1
      refine ⟨.elim e aD, congrArg₂ Raw.app he hh.2, ?_⟩
      funext η
      change eval M fD η (eval M aD η) = eval M e η (eval M aD η)
      rw [heval]
  | @appRight f a a' h ih =>
    cases d with
    | hyp i hi => cases hd
    | intro b => cases hd
    | @elim Γ C A fD aD =>
      have hh := Raw.app.inj hd
      obtain ⟨e, he, heval⟩ := ih aD hh.2
      refine ⟨.elim fD e, congrArg₂ Raw.app hh.1 he, ?_⟩
      funext η
      change eval M fD η (eval M aD η) = eval M fD η (eval M e η)
      rw [heval]

theorem beta_eval_eq (M : Nat → Type u) {Γ : Ctx} {A : Ty}
    (d e : Deduction Γ A) (h : Beta (readback d) (readback e)) :
    eval M d = eval M e := by
  obtain ⟨k, hk, heval⟩ := beta_target_data M h d rfl
  exact heval.trans (eval_eq_of_readback_eq M k e hk)

theorem betaSteps_target_data (M : Nat → Type u) {s t : Raw} (h : BetaSteps s t)
    {Γ : Ctx} {A : Ty} (d : Deduction Γ A) (hd : readback d = s) :
    ∃ e : Deduction Γ A, readback e = t ∧ eval M d = eval M e := by
  induction h with
  | refl => exact ⟨d, hd, rfl⟩
  | tail h step ih =>
    obtain ⟨e, he, hde⟩ := ih
    obtain ⟨f, hf, hef⟩ := beta_target_data M step e he
    exact ⟨f, hf, hde.trans hef⟩

theorem betaSteps_eval_eq (M : Nat → Type u) {Γ : Ctx} {A : Ty}
    (d e : Deduction Γ A) (h : BetaSteps (readback d) (readback e)) :
    eval M d = eval M e := by
  obtain ⟨k, hk, heval⟩ := betaSteps_target_data M h d rfl
  exact heval.trans (eval_eq_of_readback_eq M k e hk)

theorem betaConv_eval_eq (M : Nat → Type u) {Γ : Ctx} {A : Ty}
    (d e : Deduction Γ A) (h : BetaConv (readback d) (readback e)) :
    eval M d = eval M e := by
  obtain ⟨w, hdw, hew⟩ := (betaConv_iff_join (readback d) (readback e)).mp h
  have hw : HasType Γ w A := hdw.preserve_type (readback_typing d)
  obtain ⟨k, hk⟩ := correspondence.mp hw
  have hdk : BetaSteps (readback d) (readback k) := by
    rw [hk]
    exact hdw
  have hek : BetaSteps (readback e) (readback k) := by
    rw [hk]
    exact hew
  exact (betaSteps_eval_eq M d k hdk).trans (betaSteps_eval_eq M e k hek).symm

theorem represented_betaConv_eq (M : Nat → Type u) {Γ : Ctx} {A : Ty} {s t : Raw}
    {F G : Env M Γ → Interpret M A}
    (hF : Represented M Γ s A F) (hG : Represented M Γ t A G)
    (h : BetaConv s t) : F = G := by
  rcases hF with ⟨d, hd, rfl⟩
  rcases hG with ⟨e, he, rfl⟩
  apply betaConv_eval_eq M d e
  rw [hd, he]
  exact h

end Lemmatheca.TypeTheory.STLC.Semantics.Substitution
