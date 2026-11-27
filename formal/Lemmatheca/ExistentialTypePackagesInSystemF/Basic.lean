import Lemmatheca.BetaReductionAndTypePreservationInSystemF.Basic

/-! Existential packages retain a fixed ambient result beneath the hidden-type binder. -/
namespace Lemmatheca.TypeTheory.SystemF

namespace Ty

/-- The lifted successor reserves the result position while fixing hidden zero. -/
def packageHandler (P : Ty) : Ty :=
  .all (.arr (rename (STLC.liftRen Nat.succ) P) (.var 1))

def existential (P : Ty) : Ty := .all (.arr (packageHandler P) (.var 0))

def packageClient (P R : Ty) : Ty := .all (.arr P (weaken R))

theorem existential_scoped {n : Nat} {P : Ty} (hP : Scoped (n + 1) P) :
    Scoped n (existential P) := by
  have hQ := hP.rename ((Ty.Bounded.succ n).lift)
  exact ⟨⟨hQ, by change 1 < n + 2; omega⟩, Nat.zero_lt_succ n⟩

/-- This equality is the hidden-zero/ambient-successor image calculation. -/
theorem package_result_restore (P R : Ty) :
    subst (liftSub (singleSub R)) (rename (STLC.liftRen Nat.succ) P) = P := by
  rw [subst_rename]
  calc
    subst (liftSub (singleSub R) ∘ STLC.liftRen Nat.succ) P = subst Ty.var P := by
      apply subst_congr
      intro i
      cases i <;> rfl
    _ = P := subst_id P

theorem packageHandler_opening (P R : Ty) :
    subst0 (packageHandler P) R = packageClient P R := by
  change Ty.all (.arr
    (subst (liftSub (singleSub R)) (rename (STLC.liftRen Nat.succ) P))
    (weaken R)) = packageClient P R
  rw [package_result_restore]
  rfl

theorem weaken_ne_var_zero (R : Ty) : weaken R ≠ .var 0 := by
  cases R with
  | var i =>
    change Ty.var (i + 1) ≠ Ty.var 0
    intro h
    exact Nat.noConfusion (Ty.var.inj h)
  | arr A B => intro h; cases h
  | all A => intro h; cases h

end Ty

namespace Raw

def pack (P U : Ty) (u : Raw) : Raw :=
  .typeLam (.lam (Ty.packageHandler P)
    (.app (.typeApp (.var 0) (Ty.weaken U)) (weaken (typeWeaken u))))

def packageClient (P : Ty) (t : Raw) : Raw := .typeLam (.lam P t)

def unpack (P R : Ty) (p t : Raw) : Raw :=
  .app (.typeApp p R) (packageClient P t)

/-- The first package contraction uses this exact opening of the packing body. -/
theorem pack_typeOpening (P U R : Ty) (u : Raw) :
    typeSubst0 (.lam (Ty.packageHandler P)
      (.app (.typeApp (.var 0) (Ty.weaken U)) (weaken (typeWeaken u)))) R =
      .lam (Ty.packageClient P R) (.app (.typeApp (.var 0) U) (weaken u)) := by
  have hcancel : typeSubst (Ty.singleSub R) (weaken (typeWeaken u)) = weaken u := by
    change typeSubst (Ty.singleSub R) (rename Nat.succ (typeWeaken u)) = _
    rw [typeSubst_rename]
    change weaken (typeSubst0 (typeWeaken u) R) = weaken u
    rw [typeSubst0_typeWeaken]
  change Raw.lam (Ty.subst0 (Ty.packageHandler P) R)
    (.app (.typeApp (.var 0) (Ty.subst0 (Ty.weaken U) R))
      (typeSubst (Ty.singleSub R) (weaken (typeWeaken u)))) = _
  rw [Ty.packageHandler_opening, Ty.subst0_weaken, hcancel]

/-- The second package contraction substitutes the complete client image. -/
theorem pack_handlerOpening (U : Ty) (u k : Raw) :
    subst0 (.app (.typeApp (.var 0) U) (weaken u)) k =
      .app (.typeApp k U) u := by
  change Raw.app (.typeApp k U) (subst0 (weaken u) k) = _
  rw [subst0_weaken]

end Raw

namespace HasType

theorem pack {n : Nat} {Γ : Ctx} {P U : Ty} {u : Raw}
    (hΓ : WF n Γ) (hP : Scoped (n + 1) P) (hU : Scoped n U)
    (hu : HasType n Γ u (Ty.subst0 P U)) :
    HasType n Γ (Raw.pack P U u) (Ty.existential P) := by
  have hH : Scoped (n + 1) (Ty.packageHandler P) := (Ty.existential_scoped hP).1
  have hΓw : WF (n + 1) (Γ.map Ty.weaken) := (WF.weaken_iff n Γ).mpr hΓ
  have hh : HasType (n + 1) (Ty.packageHandler P :: Γ.map Ty.weaken)
      (.var 0) (Ty.packageHandler P) := HasType.var ⟨hH, hΓw⟩ rfl
  have hWU := (Ty.scoped_weaken_iff n U).mpr hU
  have hhU := HasType.typeApp
    (A := .arr (Ty.rename (STLC.liftRen Nat.succ) P) (.var 1)) hh hWU
  have hopen :
      Ty.subst0 (.arr (Ty.rename (STLC.liftRen Nat.succ) P) (.var 1))
        (Ty.weaken U) = .arr (Ty.weaken (Ty.subst0 P U)) (.var 0) := by
    change Ty.arr (Ty.subst0 (Ty.rename (STLC.liftRen Nat.succ) P) (Ty.weaken U))
      (.var 0) = _
    exact congrArg (fun A => Ty.arr A (.var 0)) (Ty.rename_subst0 Nat.succ P U).symm
  rw [hopen] at hhU
  exact HasType.typeLam (HasType.lam hH (HasType.app hhU (hu.typeWeaken.weaken hH)))

theorem unpack {n : Nat} {Γ : Ctx} {P R : Ty} {p t : Raw}
    (hΓ : WF n Γ) (hP : Scoped (n + 1) P) (hR : Scoped n R)
    (hp : HasType n Γ p (Ty.existential P))
    (ht : HasType (n + 1) (P :: Γ.map Ty.weaken) t (Ty.weaken R)) :
    HasType n Γ (Raw.unpack P R p t) R := by
  have _hΓw : WF (n + 1) (Γ.map Ty.weaken) := (WF.weaken_iff n Γ).mpr hΓ
  have hk : HasType n Γ (Raw.packageClient P t) (Ty.packageClient P R) :=
    HasType.typeLam (HasType.lam hP ht)
  have hpR := HasType.typeApp (A := .arr (Ty.packageHandler P) (.var 0)) hp hR
  change HasType n Γ (.typeApp p R) (.arr (Ty.subst0 (Ty.packageHandler P) R) R) at hpR
  rw [Ty.packageHandler_opening] at hpR
  exact HasType.app hpR hk

/-- General substitution acts on the head P as well as the weakened ambient tail. -/
theorem openedPackageBranch {n : Nat} {Γ : Ctx} {P R U : Ty} {t : Raw}
    (ht : HasType (n + 1) (P :: Γ.map Ty.weaken) t (Ty.weaken R))
    (hU : Scoped n U) :
    HasType n (Ty.subst0 P U :: Γ) (Raw.typeSubst0 t U) R := by
  have h := ht.typeSubst (Ty.singleSub_scoped hU)
  simp only [List.map_cons, Ctx.subst0_weaken] at h
  change HasType n (Ty.subst0 P U :: Γ) (Raw.typeSubst0 t U)
    (Ty.subst0 (Ty.weaken R) U) at h
  rw [Ty.subst0_weaken] at h
  exact h

end HasType

namespace Beta

/-- The specified four-edge path ends in type opening followed by term opening. -/
theorem unpack_pack (P U R : Ty) (u t : Raw) :
    Relation.ReflTransGen Beta (Raw.unpack P R (Raw.pack P U u) t)
      (Raw.subst0 (Raw.typeSubst0 t U) u) := by
  have h₁ : Beta (.typeApp (Raw.pack P U u) R)
      (.lam (Ty.packageClient P R) (.app (.typeApp (.var 0) U) (Raw.weaken u))) := by
    simpa only [Raw.pack, Raw.pack_typeOpening] using
      (Beta.typeBeta (t := .lam (Ty.packageHandler P)
        (.app (.typeApp (.var 0) (Ty.weaken U)) (Raw.weaken (Raw.typeWeaken u))))
        (U := R))
  have h₂ : Beta (.app
      (.lam (Ty.packageClient P R) (.app (.typeApp (.var 0) U) (Raw.weaken u)))
      (Raw.packageClient P t)) (.app (.typeApp (Raw.packageClient P t) U) u) := by
    simpa only [Raw.pack_handlerOpening] using
      (Beta.termBeta (A := Ty.packageClient P R)
        (t := .app (.typeApp (.var 0) U) (Raw.weaken u)) (a := Raw.packageClient P t))
  have h₃ : Beta (.app (.typeApp (Raw.packageClient P t) U) u)
      (.app (.lam (Ty.subst0 P U) (Raw.typeSubst0 t U)) u) :=
    Beta.appL (Beta.typeBeta (t := .lam P t) (U := U))
  have h₄ : Beta (.app (.lam (Ty.subst0 P U) (Raw.typeSubst0 t U)) u)
      (Raw.subst0 (Raw.typeSubst0 t U) u) := Beta.termBeta
  exact (((Relation.ReflTransGen.single (Beta.appL h₁)).tail h₂).tail h₃).tail h₄

end Beta

end Lemmatheca.TypeTheory.SystemF
