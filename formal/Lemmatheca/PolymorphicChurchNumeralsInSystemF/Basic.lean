import Lemmatheca.BetaReductionAndTypePreservationInSystemF.Basic
import Mathlib.Logic.Function.Iterate

/-! Specified System F numerals use native finite iteration of Raw.app directly. -/
namespace Lemmatheca.TypeTheory.SystemF

namespace Ty

def churchNat : Ty := .all (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))

theorem churchNat_closed : Closed churchNat := by
  simp [Closed, Scoped, churchNat]

end Ty

namespace Raw

def churchNumeral (r : Nat) : Raw :=
  .typeLam (.lam (.arr (.var 0) (.var 0))
    (.lam (.var 0) ((Raw.app (.var 1))^[r] (.var 0))))

def churchSucc : Raw :=
  .lam Ty.churchNat (.typeLam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
    (.app (.var 1) (.app (.app (.typeApp (.var 2) (.var 0)) (.var 1)) (.var 0))))))

def churchAdd : Raw :=
  .lam Ty.churchNat (.lam Ty.churchNat
    (.typeLam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
      (.app (.app (.typeApp (.var 3) (.var 0)) (.var 1))
        (.app (.app (.typeApp (.var 2) (.var 0)) (.var 1)) (.var 0)))))))

private theorem typeSubst_spine (τ : Ty.Sub) (f x : Raw) (r : Nat) :
    typeSubst τ ((Raw.app f)^[r] x) =
      (Raw.app (typeSubst τ f))^[r] (typeSubst τ x) :=
  (Function.Semiconj.iterate_right
    (f := typeSubst τ) (ga := Raw.app f) (gb := Raw.app (typeSubst τ f))
    (fun _ => rfl) r) x

private theorem subst_spine (σ : Sub) (f x : Raw) (r : Nat) :
    subst σ ((Raw.app f)^[r] x) = (Raw.app (subst σ f))^[r] (subst σ x) :=
  (Function.Semiconj.iterate_right
    (f := subst σ) (ga := Raw.app f) (gb := Raw.app (subst σ f))
    (fun _ => rfl) r) x

/-- The actual type-root contractum, uniformly in the native count and carrier. -/
theorem churchNumeral_typeOpening (r : Nat) (U : Ty) :
    typeSubst0 (.lam (.arr (.var 0) (.var 0))
      (.lam (.var 0) ((Raw.app (.var 1))^[r] (.var 0)))) U =
      .lam (.arr U U) (.lam U ((Raw.app (.var 1))^[r] (.var 0))) := by
  simp only [typeSubst0, typeSubst, Ty.subst, Ty.singleSub, typeSubst_spine]

/-- Opening the step input retains the remaining binder and weakens its whole image. -/
theorem churchNumeral_stepOpening (r : Nat) (U : Ty) (f : Raw) :
    subst0 (.lam U ((Raw.app (.var 1))^[r] (.var 0))) f =
      .lam U ((Raw.app (weaken f))^[r] (.var 0)) := by
  simp only [subst0, subst, subst_spine, liftSub, singleSub]

end Raw

namespace HasType

theorem iterateApp {a : Nat} {Γ : Ctx} {U : Ty} {f x : Raw}
    (hf : HasType a Γ f (.arr U U)) (hx : HasType a Γ x U) (r : Nat) :
    HasType a Γ ((Raw.app f)^[r] x) U := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact HasType.app hf ih

theorem churchNumeral {a : Nat} {Γ : Ctx} (hΓ : WF a Γ) (r : Nat) :
    HasType a Γ (Raw.churchNumeral r) Ty.churchNat := by
  have hv : Scoped (a + 1) (.var 0) := Nat.zero_lt_succ a
  have hΓ' := (WF.weaken_iff a Γ).mpr hΓ
  have hbody : WF (a + 1)
      (.var 0 :: .arr (.var 0) (.var 0) :: Γ.map Ty.weaken) := ⟨hv, ⟨⟨hv, hv⟩, hΓ'⟩⟩
  apply HasType.typeLam
  apply HasType.lam (A := .arr (.var 0) (.var 0)) ⟨hv, hv⟩
  apply HasType.lam (A := .var 0) hv
  exact iterateApp (HasType.var hbody rfl) (HasType.var hbody rfl) r

theorem churchSucc {a : Nat} {Γ : Ctx} (hΓ : WF a Γ) :
    HasType a Γ Raw.churchSucc (.arr Ty.churchNat Ty.churchNat) := by
  have hN : Scoped a Ty.churchNat := Ty.churchNat_closed.mono (Nat.zero_le a)
  have hN' : Scoped (a + 1) Ty.churchNat := Ty.churchNat_closed.mono (Nat.zero_le (a + 1))
  have hwN : Ty.weaken Ty.churchNat = Ty.churchNat :=
    Ty.rename_closed Ty.churchNat_closed Nat.succ
  have hv : Scoped (a + 1) (.var 0) := Nat.zero_lt_succ a
  have hΓ' := (WF.weaken_iff a Γ).mpr hΓ
  have hbody : WF (a + 1)
      (.var 0 :: .arr (.var 0) (.var 0) :: Ty.churchNat :: Γ.map Ty.weaken) :=
    ⟨hv, ⟨⟨hv, hv⟩, ⟨hN', hΓ'⟩⟩⟩
  have hm : HasType (a + 1) _ (.var 2) Ty.churchNat := HasType.var hbody rfl
  have hf : HasType (a + 1) _ (.var 1) (.arr (.var 0) (.var 0)) := HasType.var hbody rfl
  have hx : HasType (a + 1) _ (.var 0) (.var 0) := HasType.var hbody rfl
  have hm' : HasType (a + 1) _ (.typeApp (.var 2) (.var 0))
      (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) :=
    HasType.typeApp hm hv
  apply HasType.lam hN
  apply HasType.typeLam
  simp only [List.map_cons, hwN]
  exact HasType.lam ⟨hv, hv⟩ (HasType.lam hv
    (HasType.app hf (HasType.app (HasType.app hm' hf) hx)))

theorem churchAdd {a : Nat} {Γ : Ctx} (hΓ : WF a Γ) :
    HasType a Γ Raw.churchAdd (.arr Ty.churchNat (.arr Ty.churchNat Ty.churchNat)) := by
  have hN : Scoped a Ty.churchNat := Ty.churchNat_closed.mono (Nat.zero_le a)
  have hN' : Scoped (a + 1) Ty.churchNat := Ty.churchNat_closed.mono (Nat.zero_le (a + 1))
  have hwN : Ty.weaken Ty.churchNat = Ty.churchNat :=
    Ty.rename_closed Ty.churchNat_closed Nat.succ
  have hv : Scoped (a + 1) (.var 0) := Nat.zero_lt_succ a
  have hΓ' := (WF.weaken_iff a Γ).mpr hΓ
  have hbody : WF (a + 1)
      (.var 0 :: .arr (.var 0) (.var 0) :: Ty.churchNat :: Ty.churchNat :: Γ.map Ty.weaken) :=
    ⟨hv, ⟨⟨hv, hv⟩, ⟨hN', ⟨hN', hΓ'⟩⟩⟩⟩
  have hm : HasType (a + 1) _ (.var 3) Ty.churchNat := HasType.var hbody rfl
  have hn : HasType (a + 1) _ (.var 2) Ty.churchNat := HasType.var hbody rfl
  have hf : HasType (a + 1) _ (.var 1) (.arr (.var 0) (.var 0)) := HasType.var hbody rfl
  have hx : HasType (a + 1) _ (.var 0) (.var 0) := HasType.var hbody rfl
  have hm' : HasType (a + 1) _ (.typeApp (.var 3) (.var 0))
      (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) := HasType.typeApp hm hv
  have hn' : HasType (a + 1) _ (.typeApp (.var 2) (.var 0))
      (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) := HasType.typeApp hn hv
  apply HasType.lam hN
  apply HasType.lam hN
  apply HasType.typeLam
  simp only [List.map_cons, hwN]
  exact HasType.lam ⟨hv, hv⟩ (HasType.lam hv
    (HasType.app (HasType.app hm' hf) (HasType.app (HasType.app hn' hf) hx)))

end HasType

namespace Beta

private theorem numeral_scoped (r : Nat) : RawScoped 0 0 (Raw.churchNumeral r) :=
  (HasType.churchNumeral (a := 0) (Γ := []) trivial r).toRawScoped

private theorem rename_numeral (ρ : STLC.Ren) (r : Nat) :
    Raw.rename ρ (Raw.churchNumeral r) = Raw.churchNumeral r :=
  Raw.rename_term_closed (numeral_scoped r) ρ

private theorem typeRename_numeral (ρ : STLC.Ren) (r : Nat) :
    Raw.typeRename ρ (Raw.churchNumeral r) = Raw.churchNumeral r :=
  Raw.typeRename_type_closed (numeral_scoped r) ρ

private theorem subst_numeral (σ : Raw.Sub) (r : Nat) :
    Raw.subst σ (Raw.churchNumeral r) = Raw.churchNumeral r :=
  Raw.subst_term_closed (numeral_scoped r) σ

theorem churchNumeral_application (U : Ty) (r : Nat) (f x : Raw) :
    Relation.ReflTransGen Beta
      (.app (.app (.typeApp (Raw.churchNumeral r) U) f) x)
      ((Raw.app f)^[r] x) := by
  have h₁ := Beta.typeBeta
    (t := .lam (.arr (.var 0) (.var 0)) (.lam (.var 0) ((Raw.app (.var 1))^[r] (.var 0))))
    (U := U)
  rw [Raw.churchNumeral_typeOpening] at h₁
  have h₂ := Beta.termBeta (A := .arr U U)
    (t := .lam U ((Raw.app (.var 1))^[r] (.var 0))) (a := f)
  rw [Raw.churchNumeral_stepOpening] at h₂
  have hfinal : Raw.subst0 ((Raw.app (Raw.weaken f))^[r] (.var 0)) x =
      (Raw.app f)^[r] x := by
    unfold Raw.subst0
    rw [Raw.subst_spine]
    change (Raw.app (Raw.subst0 (Raw.weaken f) x))^[r] x = _
    rw [Raw.subst0_weaken]
  have h₃ := Beta.termBeta (A := U)
    (t := (Raw.app (Raw.weaken f))^[r] (.var 0)) (a := x)
  rw [hfinal] at h₃
  exact ((Relation.ReflTransGen.single
    (Beta.appL (a := x) (Beta.appL (a := f) h₁))).tail
    (Beta.appL (a := x) h₂)).tail h₃

theorem churchSucc_numeral (r : Nat) :
    Relation.ReflTransGen Beta (.app Raw.churchSucc (Raw.churchNumeral r))
      (Raw.churchNumeral (r + 1)) := by
  have hroot : Beta (.app Raw.churchSucc (Raw.churchNumeral r))
      (.typeLam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
        (.app (.var 1) (.app (.app (.typeApp (Raw.churchNumeral r) (.var 0)) (.var 1))
          (.var 0)))))) := by
    simpa only [Raw.churchSucc, Raw.subst0, Raw.subst, Raw.liftSub, Raw.typeLiftSub,
      Raw.singleSub, Raw.weaken, Raw.typeWeaken, rename_numeral, typeRename_numeral,
      Raw.rename, Raw.typeRename] using
      (Beta.termBeta (A := Ty.churchNat)
        (t := .typeLam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
          (.app (.var 1) (.app (.app (.typeApp (.var 2) (.var 0)) (.var 1)) (.var 0))))))
        (a := Raw.churchNumeral r))
  have hb := Relation.ReflTransGen.lift (Raw.app (.var 1))
    (fun _ _ h => Beta.appR h) _ _ (churchNumeral_application (.var 0) r (.var 1) (.var 0))
  have hLam := Relation.ReflTransGen.lift (Raw.lam (.var 0))
    (fun _ _ h => Beta.lam h) _ _ hb
  have hf := Relation.ReflTransGen.lift (Raw.lam (.arr (.var 0) (.var 0)))
    (fun _ _ h => Beta.lam h) _ _ hLam
  have hTypeLam := Relation.ReflTransGen.lift Raw.typeLam
    (fun _ _ h => Beta.typeLam h) _ _ hf
  exact (Relation.ReflTransGen.single hroot).trans
    (by simpa only [Raw.churchNumeral, Function.iterate_succ_apply'] using hTypeLam)

theorem churchAdd_numerals (m n : Nat) :
    Relation.ReflTransGen Beta
      (.app (.app Raw.churchAdd (Raw.churchNumeral m)) (Raw.churchNumeral n))
      (Raw.churchNumeral (m + n)) := by
  let mid : Raw := .lam Ty.churchNat (.typeLam
    (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
      (.app (.app (.typeApp (Raw.churchNumeral m) (.var 0)) (.var 1))
        (.app (.app (.typeApp (.var 2) (.var 0)) (.var 1)) (.var 0))))))
  have h₁ : Beta (.app Raw.churchAdd (Raw.churchNumeral m)) mid := by
    simpa only [Raw.churchAdd, mid, Raw.subst0, Raw.subst, Raw.liftSub, Raw.typeLiftSub,
      Raw.singleSub, Raw.weaken, Raw.typeWeaken, rename_numeral, typeRename_numeral,
      Raw.rename, Raw.typeRename] using
      (Beta.termBeta (A := Ty.churchNat)
        (t := .lam Ty.churchNat (.typeLam
          (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
            (.app (.app (.typeApp (.var 3) (.var 0)) (.var 1))
              (.app (.app (.typeApp (.var 2) (.var 0)) (.var 1)) (.var 0)))))))
        (a := Raw.churchNumeral m))
  have h₂ : Beta (.app mid (Raw.churchNumeral n))
      (.typeLam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
        (.app (.app (.typeApp (Raw.churchNumeral m) (.var 0)) (.var 1))
          (.app (.app (.typeApp (Raw.churchNumeral n) (.var 0)) (.var 1)) (.var 0)))))) := by
    simpa only [mid, Raw.subst0, Raw.subst, subst_numeral, Raw.liftSub, Raw.typeLiftSub,
      Raw.singleSub, Raw.weaken, Raw.typeWeaken, rename_numeral, typeRename_numeral,
      Raw.rename, Raw.typeRename] using
      (Beta.termBeta (A := Ty.churchNat)
        (t := .typeLam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0)
          (.app (.app (.typeApp (Raw.churchNumeral m) (.var 0)) (.var 1))
            (.app (.app (.typeApp (.var 2) (.var 0)) (.var 1)) (.var 0))))))
        (a := Raw.churchNumeral n))
  have hi := Relation.ReflTransGen.lift
    (Raw.app (.app (.typeApp (Raw.churchNumeral m) (.var 0)) (.var 1)))
    (fun _ _ h => Beta.appR h) _ _ (churchNumeral_application (.var 0) n (.var 1) (.var 0))
  have ho := churchNumeral_application (.var 0) m (.var 1) ((Raw.app (.var 1))^[n] (.var 0))
  rw [← Function.iterate_add_apply] at ho
  have hLam := Relation.ReflTransGen.lift (Raw.lam (.var 0))
    (fun _ _ h => Beta.lam h) _ _ (hi.trans ho)
  have hf := Relation.ReflTransGen.lift (Raw.lam (.arr (.var 0) (.var 0)))
    (fun _ _ h => Beta.lam h) _ _ hLam
  have hTypeLam := Relation.ReflTransGen.lift Raw.typeLam
    (fun _ _ h => Beta.typeLam h) _ _ hf
  exact ((Relation.ReflTransGen.single (Beta.appL h₁)).tail h₂).trans hTypeLam

/-- The finite successor spine is stated for every native count, including zero. -/
theorem churchSucc_iterate (r : Nat) :
    Relation.ReflTransGen Beta
      ((Raw.app Raw.churchSucc)^[r] (Raw.churchNumeral 0))
      (Raw.churchNumeral r) := by
  induction r with
  | zero => exact .refl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (Relation.ReflTransGen.lift (Raw.app Raw.churchSucc)
      (fun _ _ h => Beta.appR h) _ _ ih).trans (churchSucc_numeral r)

end Beta

end Lemmatheca.TypeTheory.SystemF
