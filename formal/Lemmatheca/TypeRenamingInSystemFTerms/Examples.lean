import Lemmatheca.TypeRenamingInSystemFTerms.Basic
import Lemmatheca.TypeRenamingAndWeakeningInSystemF.Examples

namespace Lemmatheca.Entry.TypeRenamingInSystemFTerms

open Lemmatheca.TypeTheory.SystemF

def mixedAnnotation : Ty := .arr (.var 0) (.var 1)

def interleaved : Raw :=
  .typeLam (.lam mixedAnnotation (.typeApp (.var 1) mixedAnnotation))

theorem interleaved_scoped : RawScoped 1 1 interleaved := by
  simp [interleaved, mixedAnnotation, RawScoped, Scoped]

theorem typeWeaken_interleaved :
    Raw.typeWeaken interleaved = .typeLam
      (.lam (.arr (.var 0) (.var 2)) (.typeApp (.var 1) (.arr (.var 0) (.var 2)))) := by
  rfl

theorem weaken_interleaved :
    Raw.weaken interleaved = .typeLam
      (.lam mixedAnnotation (.typeApp (.var 2) mixedAnnotation)) := by
  rfl

theorem both_weaken_interleaved :
    Raw.typeWeaken (Raw.weaken interleaved) = .typeLam
      (.lam (.arr (.var 0) (.var 2)) (.typeApp (.var 2) (.arr (.var 0) (.var 2)))) := by
  rfl

def captureSource : Raw := .typeLam (.lam mixedAnnotation (.var 0))

def captureFaulty : Raw :=
  .typeLam (.lam (Ty.rename RenamingExamples.collapse mixedAnnotation) (.var 0))

theorem captureSource_scoped : RawScoped 1 0 captureSource := by
  simp [captureSource, mixedAnnotation, RawScoped, Scoped]

theorem captureSource_not_type_closed : ¬ RawScoped 0 0 captureSource := by
  simp [captureSource, mixedAnnotation, RawScoped, Scoped]

theorem typeRename_collapse_captureSource :
    Raw.typeRename RenamingExamples.collapse captureSource = captureSource := by
  rfl

theorem captureFaulty_value :
    captureFaulty = .typeLam (.lam (.arr (.var 0) (.var 0)) (.var 0)) := by
  rfl

theorem captureFaulty_scoped_zero : RawScoped 0 0 captureFaulty := by
  simp [captureFaulty, mixedAnnotation, RawScoped, Scoped, Ty.rename, RenamingExamples.collapse]

theorem captureFaulty_scoped_one : RawScoped 1 0 captureFaulty := by
  simp [captureFaulty, mixedAnnotation, RawScoped, Scoped, Ty.rename, RenamingExamples.collapse]

theorem capture_distinct :
    Raw.typeRename RenamingExamples.collapse captureSource ≠ captureFaulty := by
  decide

def nestedConstant : Raw := .lam (.var 0) (.lam (.var 0) (.var 1))

def nestedFaulty : Raw := .lam (.var 1) (.lam (.var 0) (.var 1))

theorem nestedConstant_typed :
    HasType 1 [] nestedConstant (.arr (.var 0) (.arr (.var 0) (.var 0))) := by
  apply HasType.lam (by simp [Scoped])
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem typeWeaken_nestedConstant :
    Raw.typeWeaken nestedConstant = .lam (.var 1) (.lam (.var 1) (.var 1)) := by
  rfl

theorem nestedFaulty_scoped : RawScoped 2 0 nestedFaulty := by
  simp [nestedFaulty, RawScoped, Scoped]

theorem nestedFaulty_typed :
    HasType 2 [] nestedFaulty (.arr (.var 1) (.arr (.var 0) (.var 1))) := by
  apply HasType.lam (by simp [Scoped])
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem nestedFaulty_not_typed :
    ¬ HasType 2 [] nestedFaulty (.arr (.var 1) (.arr (.var 1) (.var 1))) := by
  intro h
  cases h with
  | lam _ hb => cases hb

def openIdentity : Raw := .lam (.var 0) (.var 0)

theorem openIdentity_typed :
    HasType 1 [] openIdentity (.arr (.var 0) (.var 0)) := by
  apply HasType.lam (by simp [Scoped])
  exact HasType.var (by simp [WF, Scoped]) rfl

theorem openIdentity_not_weakened :
    ¬ HasType 2 [] openIdentity (.arr (.var 1) (.var 1)) := by
  intro h
  cases h

theorem typeWeaken_openIdentity :
    Raw.typeWeaken openIdentity = .lam (.var 1) (.var 0) := by
  rfl

end Lemmatheca.Entry.TypeRenamingInSystemFTerms
