import Lemmatheca.CallByValueTypeSafetyForSystemF.Basic

/-! Church Boolean programs are literal trees in the shared System F syntax.
The previously introduced closed type is `Examples.B`; it is reused directly. -/
namespace Lemmatheca.TypeTheory.SystemF

namespace Raw

def churchTrue : Raw := .typeLam (.lam (.var 0) (.lam (.var 0) (.var 1)))

def churchFalse : Raw := .typeLam (.lam (.var 0) (.lam (.var 0) (.var 0)))

/-- The result type is an actual written type-application argument. -/
def churchSelect (U : Ty) (b u v : Raw) : Raw := .app (.app (.typeApp b U) u) v

def churchNot : Raw :=
  .lam Examples.B (churchSelect Examples.B (.var 0) churchFalse churchTrue)

def churchAnd : Raw :=
  .lam Examples.B (.lam Examples.B
    (churchSelect Examples.B (.var 1) (.var 0) churchFalse))

end Raw

namespace HasType

theorem churchTrue {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    HasType n Γ Raw.churchTrue Examples.B := by
  have hv : Scoped (n + 1) (.var 0) := Nat.zero_lt_succ n
  exact HasType.typeLam (HasType.lam hv (HasType.lam hv
    (HasType.var ⟨hv, hv, (WF.weaken_iff n Γ).mpr hΓ⟩ rfl)))

theorem churchFalse {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    HasType n Γ Raw.churchFalse Examples.B := by
  have hv : Scoped (n + 1) (.var 0) := Nat.zero_lt_succ n
  exact HasType.typeLam (HasType.lam hv (HasType.lam hv
    (HasType.var ⟨hv, hv, (WF.weaken_iff n Γ).mpr hΓ⟩ rfl)))

theorem churchSelect {n : Nat} {Γ : Ctx} {U : Ty} {b u v : Raw}
    (hb : HasType n Γ b Examples.B) (hU : Scoped n U)
    (hu : HasType n Γ u U) (hv : HasType n Γ v U) :
    HasType n Γ (Raw.churchSelect U b u v) U := by
  have hf : HasType n Γ (.typeApp b U) (.arr U (.arr U U)) := by
    simpa only [Examples.B, Ty.subst0, Ty.subst, Ty.singleSub] using
      HasType.typeApp hb hU
  exact HasType.app (HasType.app hf hu) hv

theorem churchNot {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    HasType n Γ Raw.churchNot (.arr Examples.B Examples.B) := by
  have hB : Scoped n Examples.B := Examples.B_closed.mono (Nat.zero_le n)
  have hctx : WF n (Examples.B :: Γ) := ⟨hB, hΓ⟩
  exact HasType.lam hB (HasType.churchSelect
    (HasType.var hctx rfl) hB (HasType.churchFalse hctx) (HasType.churchTrue hctx))

theorem churchAnd {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    HasType n Γ Raw.churchAnd (.arr Examples.B (.arr Examples.B Examples.B)) := by
  have hB : Scoped n Examples.B := Examples.B_closed.mono (Nat.zero_le n)
  have hctx : WF n (Examples.B :: Examples.B :: Γ) := ⟨hB, hB, hΓ⟩
  exact HasType.lam hB (HasType.lam hB (HasType.churchSelect
    (HasType.var hctx rfl) hB (HasType.var hctx rfl) (HasType.churchFalse hctx)))

end HasType

namespace Beta

/-- The three edges are the type root followed by two term roots. -/
theorem churchSelect_true (U : Ty) (u v : Raw) :
    Relation.ReflTransGen Beta (Raw.churchSelect U Raw.churchTrue u v) u := by
  have h₁ : Beta (Raw.churchSelect U Raw.churchTrue u v)
      (.app (.app (.lam U (.lam U (.var 1))) u) v) :=
    Beta.appL (Beta.appL Beta.typeBeta)
  have h₂ : Beta (.app (.app (.lam U (.lam U (.var 1))) u) v)
      (.app (.lam U (Raw.weaken u)) v) := Beta.appL Beta.termBeta
  have h₃ : Beta (.app (.lam U (Raw.weaken u)) v) u := by
    simpa only [Raw.subst0_weaken] using
      (Beta.termBeta (A := U) (t := Raw.weaken u) (a := v))
  exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

theorem churchSelect_false (U : Ty) (u v : Raw) :
    Relation.ReflTransGen Beta (Raw.churchSelect U Raw.churchFalse u v) v := by
  have h₁ : Beta (Raw.churchSelect U Raw.churchFalse u v)
      (.app (.app (.lam U (.lam U (.var 0))) u) v) :=
    Beta.appL (Beta.appL Beta.typeBeta)
  have h₂ : Beta (.app (.app (.lam U (.lam U (.var 0))) u) v)
      (.app (.lam U (.var 0)) v) := Beta.appL Beta.termBeta
  have h₃ : Beta (.app (.lam U (.var 0)) v) v := Beta.termBeta
  exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

theorem churchNot_true :
    Relation.ReflTransGen Beta (.app Raw.churchNot Raw.churchTrue)
      Raw.churchFalse := by
  have h : Beta (.app Raw.churchNot Raw.churchTrue)
      (Raw.churchSelect Examples.B Raw.churchTrue Raw.churchFalse Raw.churchTrue) :=
    Beta.termBeta
  exact (Relation.ReflTransGen.single h).trans
    (churchSelect_true Examples.B Raw.churchFalse Raw.churchTrue)

theorem churchNot_false :
    Relation.ReflTransGen Beta (.app Raw.churchNot Raw.churchFalse)
      Raw.churchTrue := by
  have h : Beta (.app Raw.churchNot Raw.churchFalse)
      (Raw.churchSelect Examples.B Raw.churchFalse Raw.churchFalse Raw.churchTrue) :=
    Beta.termBeta
  exact (Relation.ReflTransGen.single h).trans
    (churchSelect_false Examples.B Raw.churchFalse Raw.churchTrue)

theorem churchAnd_true (q : Raw) :
    Relation.ReflTransGen Beta (.app (.app Raw.churchAnd Raw.churchTrue) q) q := by
  have h₁ : Beta (.app (.app Raw.churchAnd Raw.churchTrue) q)
      (.app (.lam Examples.B
        (Raw.churchSelect Examples.B Raw.churchTrue (.var 0) Raw.churchFalse)) q) :=
    Beta.appL Beta.termBeta
  have h₂ : Beta (.app (.lam Examples.B
        (Raw.churchSelect Examples.B Raw.churchTrue (.var 0) Raw.churchFalse)) q)
      (Raw.churchSelect Examples.B Raw.churchTrue q Raw.churchFalse) := Beta.termBeta
  exact ((Relation.ReflTransGen.single h₁).tail h₂).trans
    (churchSelect_true Examples.B q Raw.churchFalse)

theorem churchAnd_false (q : Raw) :
    Relation.ReflTransGen Beta (.app (.app Raw.churchAnd Raw.churchFalse) q)
      Raw.churchFalse := by
  have h₁ : Beta (.app (.app Raw.churchAnd Raw.churchFalse) q)
      (.app (.lam Examples.B
        (Raw.churchSelect Examples.B Raw.churchFalse (.var 0) Raw.churchFalse)) q) :=
    Beta.appL Beta.termBeta
  have h₂ : Beta (.app (.lam Examples.B
        (Raw.churchSelect Examples.B Raw.churchFalse (.var 0) Raw.churchFalse)) q)
      (Raw.churchSelect Examples.B Raw.churchFalse q Raw.churchFalse) := Beta.termBeta
  exact ((Relation.ReflTransGen.single h₁).tail h₂).trans
    (churchSelect_false Examples.B q Raw.churchFalse)

end Beta

namespace CBV

theorem churchSelect_true (U : Ty) {u v : Raw} (hu : Value u) (hv : Value v) :
    Relation.ReflTransGen Step (Raw.churchSelect U Raw.churchTrue u v) u := by
  have h₁ : Step (Raw.churchSelect U Raw.churchTrue u v)
      (.app (.app (.lam U (.lam U (.var 1))) u) v) :=
    Step.appL (Step.appL Step.typeBeta)
  have h₂ : Step (.app (.app (.lam U (.lam U (.var 1))) u) v)
      (.app (.lam U (Raw.weaken u)) v) := Step.appL (Step.termBeta hu)
  have h₃ : Step (.app (.lam U (Raw.weaken u)) v) u := by
    simpa only [Raw.subst0_weaken] using
      (Step.termBeta (A := U) (t := Raw.weaken u) hv)
  exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

theorem churchSelect_false (U : Ty) {u v : Raw} (hu : Value u) (hv : Value v) :
    Relation.ReflTransGen Step (Raw.churchSelect U Raw.churchFalse u v) v := by
  have h₁ : Step (Raw.churchSelect U Raw.churchFalse u v)
      (.app (.app (.lam U (.lam U (.var 0))) u) v) :=
    Step.appL (Step.appL Step.typeBeta)
  have h₂ : Step (.app (.app (.lam U (.lam U (.var 0))) u) v)
      (.app (.lam U (.var 0)) v) := Step.appL (Step.termBeta hu)
  have h₃ : Step (.app (.lam U (.var 0)) v) v := Step.termBeta hv
  exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

end CBV

end Lemmatheca.TypeTheory.SystemF
