import Lemmatheca.TypeSubstitutionInSystemFTerms.Basic
import Lemmatheca.CaptureAvoidingTypeSubstitutionInSystemF.Examples
import Lemmatheca.TypeRenamingInSystemFTerms.Examples
import Lemmatheca.SimultaneousTermSubstitutionInSystemF.Examples

namespace Lemmatheca.Entry.TypeSubstitutionInSystemFTerms

open Lemmatheca.TypeTheory.SystemF
open Lemmatheca.Entry.TypeRenamingInSystemFTerms
  (mixedAnnotation interleaved captureSource openIdentity)
open Lemmatheca.Entry.CaptureAvoidingTypeSubstitutionInSystemF
  (openArrow constantArrowSub naiveArrowLift)
open Lemmatheca.Entry.SimultaneousTermSubstitutionInSystemF (unusedBody)

def interleavedType : Ty :=
  .all (.arr mixedAnnotation (.arr mixedAnnotation (.var 1)))

def substitutedAnnotation : Ty := .arr (.var 0) (.arr (.var 1) (.var 1))

def interleavedResult : Raw :=
  .typeLam (.lam substitutedAnnotation (.typeApp (.var 1) substitutedAnnotation))

def interleavedResultType : Ty :=
  .all (.arr substitutedAnnotation (.arr substitutedAnnotation (.arr (.var 1) (.var 1))))

theorem interleaved_typed : HasType 1 [Examples.O] interleaved interleavedType := by
  unfold interleaved interleavedType
  apply HasType.typeLam
  apply HasType.lam (by simp [mixedAnnotation, Scoped])
  have hv : HasType 2 [mixedAnnotation, Ty.weaken Examples.O] (.var 1)
      (.all (.arr (.var 0) (.var 2))) :=
    HasType.var (by simp [WF, Scoped, mixedAnnotation, Examples.O, Ty.weaken, Ty.rename,
      TypeTheory.STLC.liftRen]) rfl
  exact HasType.typeApp hv (by simp [mixedAnnotation, Scoped])

theorem interleaved_subst : Raw.typeSubst constantArrowSub interleaved = interleavedResult := by
  rfl

theorem interleaved_type_subst :
    Ty.subst constantArrowSub interleavedType = interleavedResultType := by
  rfl

theorem opened_identity_body : Raw.typeSubst0 openIdentity Examples.I = unusedBody := by
  rfl

theorem captureSource_typed :
    HasType 1 [] captureSource (.all (.arr mixedAnnotation mixedAnnotation)) := by
  apply HasType.typeLam
  apply HasType.lam (by simp [mixedAnnotation, Scoped])
  exact HasType.var (by simp [WF, mixedAnnotation, Scoped]) rfl

theorem capture_subst :
    Raw.typeSubst constantArrowSub captureSource =
      .typeLam (.lam substitutedAnnotation (.var 0)) := by
  rfl

def faultyAnnotation : Ty := .arr (.var 0) (.arr (.var 0) (.var 0))

/-- The proposed type-binder action protects zero but fails to weaken old images. -/
def captureFaulty : Raw := .typeLam (.lam (Ty.subst naiveArrowLift mixedAnnotation) (.var 0))

theorem captureFaulty_value :
    captureFaulty = .typeLam (.lam faultyAnnotation (.var 0)) := by
  rfl

theorem captureFaulty_typed :
    HasType 1 [] captureFaulty (.all (.arr faultyAnnotation faultyAnnotation)) := by
  rw [captureFaulty_value]
  apply HasType.typeLam
  apply HasType.lam (by simp [faultyAnnotation, Scoped])
  exact HasType.var (by simp [WF, faultyAnnotation, Scoped]) rfl

theorem captureFaulty_closed : RawScoped 0 0 captureFaulty := by
  rw [captureFaulty_value]
  simp [RawScoped, faultyAnnotation, Scoped]

theorem capture_types_distinct :
    Ty.all (.arr substitutedAnnotation substitutedAnnotation) ≠
      Ty.all (.arr faultyAnnotation faultyAnnotation) := by
  decide

def identitySub : Raw.Sub := fun _ => openIdentity

def transformedIdentitySub : Raw.Sub := fun i => Raw.typeSubst constantArrowSub (identitySub i)

theorem identity_image_subst :
    Raw.typeSubst constantArrowSub openIdentity = .lam openArrow (.var 0) := by
  rfl

theorem source_transform_required :
    Raw.typeSubst constantArrowSub (Raw.subst identitySub openIdentity) ≠
      Raw.subst transformedIdentitySub openIdentity := by
  decide

theorem image_transform_required :
    Raw.typeSubst constantArrowSub (Raw.subst identitySub (.var 0)) ≠
      Raw.subst identitySub (Raw.typeSubst constantArrowSub (.var 0)) := by
  decide

def tailTypeSub : Ty.Sub
  | 0 => openArrow
  | _ + 1 => .var 99

theorem tailTypeSub_scoped : Ty.SubScoped 1 1 tailTypeSub := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp [tailTypeSub, openArrow, Scoped]

theorem tailTypeSub_bad_not_scoped (i : Nat) : ¬ Scoped 1 (tailTypeSub (i + 1)) := by
  simp [tailTypeSub, Scoped]

theorem tailTypeSub_agrees (i : Nat) (hi : i < 1) :
    tailTypeSub i = constantArrowSub i := by
  have hi0 : i = 0 := by omega
  subst i
  rfl

end Lemmatheca.Entry.TypeSubstitutionInSystemFTerms
