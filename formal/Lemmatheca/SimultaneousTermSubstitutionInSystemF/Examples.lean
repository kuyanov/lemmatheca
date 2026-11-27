import Lemmatheca.SimultaneousTermSubstitutionInSystemF.Basic
import Lemmatheca.TypeRenamingInSystemFTerms.Examples
import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Examples

namespace Lemmatheca.Entry.SimultaneousTermSubstitutionInSystemF

open Lemmatheca.TypeTheory.SystemF

theorem one_pass_swap {σ : Raw.Sub} (h0 : σ 0 = .var 1) (h1 : σ 1 = .var 0) :
    Raw.subst σ (.var 0) = .var 1 ∧
      Raw.subst σ (Raw.subst σ (.var 0)) = .var 0 := by
  constructor
  · exact h0
  · simpa only [Raw.subst, h0] using h1

def openImage : Raw := .lam (.var 0) (.var 1)

def alternatingSource : Raw := .lam (.var 0) (.typeLam (.lam (.var 0) (.var 2)))

def alternatingType : Ty :=
  .arr (.var 0) (.all (.arr (.var 0) (.arr (.var 1) (.var 1))))

def alternatingResult : Raw :=
  .lam (.var 0) (.typeLam (.lam (.var 0) (.lam (.var 1) (.var 3))))

theorem openImage_typed :
    HasType 1 [.var 0] openImage (.arr (.var 0) (.var 0)) := by
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem alternatingSource_typed :
    HasType 1 [.arr (.var 0) (.var 0)] alternatingSource alternatingType := by
  apply HasType.lam (by simp [Scoped])
  apply HasType.typeLam
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped, Ty.weaken, Ty.rename]) rfl

theorem weaken_openImage : Raw.weaken openImage = .lam (.var 0) (.var 2) := by
  rfl

theorem typeWeaken_weaken_openImage :
    Raw.typeWeaken (Raw.weaken openImage) = .lam (.var 1) (.var 2) := by
  rfl

theorem weaken_typeWeaken_weaken_openImage :
    Raw.weaken (Raw.typeWeaken (Raw.weaken openImage)) = .lam (.var 1) (.var 3) := by
  rfl

theorem alternating_selected_image {σ : Raw.Sub} (h0 : σ 0 = openImage) :
    Raw.liftSub (Raw.typeLiftSub (Raw.liftSub σ)) 2 =
      .lam (.var 1) (.var 3) := by
  change Raw.weaken (Raw.typeWeaken (Raw.weaken (σ 0))) = _
  rw [h0]
  rfl

theorem alternating_subst {σ : Raw.Sub} (h0 : σ 0 = openImage) :
    Raw.subst σ alternatingSource = alternatingResult := by
  simp only [alternatingSource, Raw.subst, alternating_selected_image h0, alternatingResult]

theorem alternating_respects {σ : Raw.Sub} (h0 : σ 0 = openImage) :
    SubRespects 1 [.arr (.var 0) (.var 0)] [.var 0] σ := by
  intro i A hi
  cases i with
  | zero =>
    cases hi
    simpa only [h0] using openImage_typed
  | succ i => cases hi

theorem alternating_subst_typed {σ : Raw.Sub} (h0 : σ 0 = openImage) :
    HasType 1 [.var 0] (Raw.subst σ alternatingSource) alternatingType := by
  exact HasType.subst alternatingSource_typed (alternating_respects h0)
    (by simp [WF, Scoped])

/-- The wrong unlifted map at a term binder is explicitly constant. -/
def termCaptureSub : Raw.Sub := fun _ => .var 0

theorem termCapture_source_typed :
    HasType 2 [.var 1] openImage (.arr (.var 0) (.var 1)) := by
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem termCapture_respects :
    SubRespects 2 [.var 1] [.var 1] termCaptureSub := by
  intro i A hi
  cases i with
  | zero =>
    cases hi
    exact HasType.var (by simp [WF, Scoped]) rfl
  | succ i => cases hi

theorem termCapture_subst : Raw.subst termCaptureSub openImage = openImage := by
  rfl

theorem termCapture_faulty_value :
    Raw.lam (.var 0) (Raw.subst termCaptureSub (.var 1)) =
      Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity := by
  rfl

theorem termCapture_faulty_typed :
    HasType 2 [.var 1] Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity
      (.arr (.var 0) (.var 0)) := by
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem termCapture_faulty_not_typed :
    ¬ HasType 2 [.var 1] Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity
      (.arr (.var 0) (.var 1)) := by
  intro h
  have heq := HasType.unique termCapture_faulty_typed h
  cases heq

theorem typeCapture_source_typed :
    HasType 1 [.arr (.var 0) (.var 0)] (.typeLam (.var 0))
      (.all (.arr (.var 1) (.var 1))) := by
  apply HasType.typeLam
  exact HasType.var (by simp [WF, Scoped, Ty.weaken, Ty.rename]) rfl

theorem typeCapture_subst {σ : Raw.Sub}
    (h0 : σ 0 = Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity) :
    Raw.subst σ (.typeLam (.var 0)) = .typeLam (.lam (.var 1) (.var 0)) := by
  change Raw.typeLam (Raw.typeWeaken (σ 0)) = _
  rw [h0]
  rfl

theorem typeCapture_correct_typed :
    HasType 1 [] (.typeLam (.lam (.var 1) (.var 0)))
      (.all (.arr (.var 1) (.var 1))) := by
  apply HasType.typeLam
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem typeCapture_faulty_value {σ : Raw.Sub}
    (h0 : σ 0 = Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity) :
    Raw.typeLam (Raw.subst σ (.var 0)) =
      Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId := by
  change Raw.typeLam (σ 0) = _
  rw [h0]
  rfl

theorem typeCapture_faulty_not_typed :
    ¬ HasType 1 [] Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId
      (.all (.arr (.var 1) (.var 1))) := by
  intro h
  have heq := HasType.unique
    (Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_typed
      (n := 1) (Γ := []) trivial) h
  change (Ty.all (.arr (.var 0) (.var 0))) = .all (.arr (.var 1) (.var 1)) at heq
  cases heq

def unusedBody : Raw := .lam Examples.I (.var 0)

theorem unusedBody_typed : HasType 0 [] unusedBody (.arr Examples.I Examples.I) := by
  apply HasType.lam Examples.I_closed
  exact HasType.var ⟨Examples.I_closed, trivial⟩ rfl

def badTail : Raw := .lam (.var 99) (.var 99)

def tailSub : Raw.Sub
  | 0 => openImage
  | _ + 1 => badTail

theorem badTail_not_scoped : ¬ RawScoped 1 1 badTail := by
  simp [badTail, RawScoped, Scoped]

end Lemmatheca.Entry.SimultaneousTermSubstitutionInSystemF
