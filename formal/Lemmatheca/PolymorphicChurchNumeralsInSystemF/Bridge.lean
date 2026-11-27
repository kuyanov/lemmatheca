import Lemmatheca.PolymorphicChurchNumeralsInSystemF.Basic
import Lemmatheca.EmbeddingSimplyTypedLambdaTermsIntoSystemF.Basic
import Lemmatheca.ChurchNumeralsInSimplyTypedLambdaCalculus.Numerals

/-! The actual old simply typed family is connected through the established literal maps. -/
namespace Lemmatheca.TypeTheory.SystemF.STLCEmbedding

theorem embed_churchIterate (f x : STLC.Raw) (r : Nat) :
    embed (STLC.Church.iterateRaw f x r) = (Raw.app (embed f))^[r] (embed x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simpa only [STLC.Church.iterateRaw, embed, Function.iterate_succ_apply'] using
      congrArg (Raw.app (embed f)) ih

theorem churchNumeral_typeApp (A : STLC.Ty) (r : Nat) :
    Beta (.typeApp (Raw.churchNumeral r) (embedTy A))
      (embed (STLC.Church.numeral A r)) := by
  have h := Beta.typeBeta
    (t := .lam (.arr (.var 0) (.var 0)) (.lam (.var 0) ((Raw.app (.var 1))^[r] (.var 0))))
    (U := embedTy A)
  rw [Raw.churchNumeral_typeOpening] at h
  simpa only [Raw.churchNumeral, STLC.Church.numeral, embed, embedTy, embed_churchIterate] using h

end Lemmatheca.TypeTheory.SystemF.STLCEmbedding
