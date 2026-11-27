import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Basic

/-! Exact checking for the supplied, fully annotated System F raw syntax. -/
namespace Lemmatheca.TypeTheory.SystemF

/-- Every stored assumption is checked, including unused assumptions. -/
def wfTest : Nat → Ctx → Bool
  | _, [] => true
  | n, A :: Γ => scopedTest n A && wfTest n Γ

/-- Existence of a result for one fixed annotated input. -/
def Typable (n : Nat) (Γ : Ctx) (t : Raw) : Prop := ∃ A, HasType n Γ t A

/-- Recursive calls use immediate raw children, even under changing binders. -/
def infer (n : Nat) (Γ : Ctx) (t : Raw) : Option Ty :=
  if wfTest n Γ then
    match t with
    | .var i => Γ[i]?
    | .lam A u =>
        if scopedTest n A then (infer n (A :: Γ) u).map (Ty.arr A) else none
    | .app f a =>
        match infer n Γ f with
        | some (.arr D B) => if infer n Γ a = some D then some B else none
        | _ => none
    | .typeLam u => (infer (n + 1) (Γ.map Ty.weaken) u).map Ty.all
    | .typeApp u U =>
        if scopedTest n U then
          match infer n Γ u with
          | some (.all A) => some (Ty.subst0 A U)
          | _ => none
        else none
  else none

/-- Reject an unscoped expected type and compare the exact synthesis result. -/
def check (n : Nat) (Γ : Ctx) (t : Raw) (E : Ty) : Bool :=
  scopedTest n E && decide (infer n Γ t = some E)

theorem wfTest_eq_true (n : Nat) (Γ : Ctx) :
    wfTest n Γ = true ↔ WF n Γ := by
  induction Γ with
  | nil => simp only [wfTest, WF]
  | cons A Γ ih => simp only [wfTest, Bool.and_eq_true, scopedTest_eq_true, ih, WF]

theorem infer_contextWF {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (h : infer n Γ t = some A) : WF n Γ := by
  by_cases hΓ : wfTest n Γ = true
  · exact (wfTest_eq_true n Γ).mp hΓ
  · rw [infer.eq_def, ite_eq_right hΓ] at h
    cases h

theorem infer_var_eq_some_iff (n : Nat) (Γ : Ctx) (i : Nat) (C : Ty)
    (hΓ : WF n Γ) :
    infer n Γ (.var i) = some C ↔ Γ[i]? = some C := by
  rw [infer, ite_eq_left ((wfTest_eq_true n Γ).mpr hΓ)]

theorem infer_lam_eq_some_iff (n : Nat) (Γ : Ctx) (A C : Ty) (u : Raw)
    (hΓ : WF n Γ) :
    infer n Γ (.lam A u) = some C ↔
      ∃ B, C = .arr A B ∧ Scoped n A ∧ infer n (A :: Γ) u = some B := by
  rw [infer, ite_eq_left ((wfTest_eq_true n Γ).mpr hΓ)]
  by_cases hA : scopedTest n A = true
  · have hs := (scopedTest_eq_true n A).mp hA
    rw [ite_eq_left hA]
    cases hu : infer n (A :: Γ) u with
    | none => simp [hs]
    | some B => simp [hs, eq_comm]
  · have hs : ¬ Scoped n A := fun h => hA ((scopedTest_eq_true n A).mpr h)
    simp [hA, hs]

theorem infer_app_eq_some_iff (n : Nat) (Γ : Ctx) (f a : Raw) (C : Ty)
    (hΓ : WF n Γ) :
    infer n Γ (.app f a) = some C ↔
      ∃ D, infer n Γ f = some (.arr D C) ∧ infer n Γ a = some D := by
  rw [infer, ite_eq_left ((wfTest_eq_true n Γ).mpr hΓ)]
  cases hf : infer n Γ f with
  | none => simp
  | some T =>
    cases T with
    | var i => simp
    | all A => simp
    | arr D B =>
      by_cases ha : infer n Γ a = some D
      · simp [ha, eq_comm]
      · simp [ha, Ne.symm ha, eq_comm]

theorem infer_typeLam_eq_some_iff (n : Nat) (Γ : Ctx) (u : Raw) (C : Ty)
    (hΓ : WF n Γ) :
    infer n Γ (.typeLam u) = some C ↔
      ∃ A, C = .all A ∧ infer (n + 1) (Γ.map Ty.weaken) u = some A := by
  rw [infer, ite_eq_left ((wfTest_eq_true n Γ).mpr hΓ)]
  cases hu : infer (n + 1) (Γ.map Ty.weaken) u with
  | none => simp
  | some A => simp [eq_comm]

theorem infer_typeApp_eq_some_iff (n : Nat) (Γ : Ctx) (u : Raw) (U C : Ty)
    (hΓ : WF n Γ) :
    infer n Γ (.typeApp u U) = some C ↔
      Scoped n U ∧ ∃ A, infer n Γ u = some (.all A) ∧ C = Ty.subst0 A U := by
  rw [infer, ite_eq_left ((wfTest_eq_true n Γ).mpr hΓ)]
  by_cases hU : scopedTest n U = true
  · have hs := (scopedTest_eq_true n U).mp hU
    rw [ite_eq_left hU]
    cases hu : infer n Γ u with
    | none => simp [hs]
    | some T =>
      cases T with
      | var i => simp [hs]
      | arr A B => simp [hs]
      | all A => simp [hs, eq_comm]
  · have hs : ¬ Scoped n U := fun h => hU ((scopedTest_eq_true n U).mpr h)
    simp [hU, hs]

theorem infer_sound {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (h : infer n Γ t = some A) : HasType n Γ t A := by
  induction t generalizing n Γ A with
  | var i =>
    have hΓ := infer_contextWF h
    exact HasType.var hΓ ((infer_var_eq_some_iff n Γ i A hΓ).mp h)
  | lam D u ih =>
    obtain ⟨B, rfl, hD, hu⟩ :=
      (infer_lam_eq_some_iff n Γ D A u (infer_contextWF h)).mp h
    exact HasType.lam hD (ih hu)
  | app f a ihf iha =>
    obtain ⟨D, hf, ha⟩ :=
      (infer_app_eq_some_iff n Γ f a A (infer_contextWF h)).mp h
    exact HasType.app (ihf hf) (iha ha)
  | typeLam u ih =>
    obtain ⟨B, rfl, hu⟩ :=
      (infer_typeLam_eq_some_iff n Γ u A (infer_contextWF h)).mp h
    exact HasType.typeLam (ih hu)
  | typeApp u U ih =>
    obtain ⟨hU, B, hu, rfl⟩ :=
      (infer_typeApp_eq_some_iff n Γ u U A (infer_contextWF h)).mp h
    exact HasType.typeApp (ih hu) hU

theorem infer_complete {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType n Γ t A) : infer n Γ t = some A := by
  induction h with
  | var hΓ hi => exact (infer_var_eq_some_iff _ _ _ _ hΓ).mpr hi
  | lam hA ht ih =>
    apply (infer_lam_eq_some_iff _ _ _ _ _ (HasType.lam hA ht).contextWF).mpr
    exact ⟨_, rfl, hA, ih⟩
  | app hf ha ihf iha =>
    apply (infer_app_eq_some_iff _ _ _ _ _ hf.contextWF).mpr
    exact ⟨_, ihf, iha⟩
  | typeLam ht ih =>
    apply (infer_typeLam_eq_some_iff _ _ _ _ (HasType.typeLam ht).contextWF).mpr
    exact ⟨_, rfl, ih⟩
  | typeApp ht hU ih =>
    apply (infer_typeApp_eq_some_iff _ _ _ _ _ ht.contextWF).mpr
    exact ⟨hU, _, ih, rfl⟩

theorem infer_eq_some_iff (n : Nat) (Γ : Ctx) (t : Raw) (A : Ty) :
    infer n Γ t = some A ↔ HasType n Γ t A := by
  exact ⟨infer_sound, infer_complete⟩

theorem infer_eq_none_iff (n : Nat) (Γ : Ctx) (t : Raw) :
    infer n Γ t = none ↔ ¬ Typable n Γ t := by
  constructor
  · intro h ⟨A, hA⟩
    have hs := infer_complete hA
    rw [h] at hs
    cases hs
  · intro h
    cases hs : infer n Γ t with
    | none => rfl
    | some A => exact False.elim (h ⟨A, infer_sound hs⟩)

theorem check_eq_true_iff (n : Nat) (Γ : Ctx) (t : Raw) (E : Ty) :
    check n Γ t E = true ↔ HasType n Γ t E := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, scopedTest_eq_true,
    infer_eq_some_iff]
  exact ⟨And.right, fun h => ⟨h.typeScoped, h⟩⟩

theorem check_eq_false_iff (n : Nat) (Γ : Ctx) (t : Raw) (E : Ty) :
    check n Γ t E = false ↔ ¬ HasType n Γ t E := by
  rw [Bool.eq_false_iff]
  exact not_congr (check_eq_true_iff n Γ t E)

/-- Decision target whose construction will inspect the Boolean expected-type check. -/
def typingDecision (n : Nat) (Γ : Ctx) (t : Raw) (E : Ty) :
    Decidable (HasType n Γ t E) := by
  exact decidable_of_iff (check n Γ t E = true) (check_eq_true_iff n Γ t E)

/-- Decision target whose construction will inspect the actual optional result. -/
def typabilityDecision (n : Nat) (Γ : Ctx) (t : Raw) :
    Decidable (Typable n Γ t) := by
  exact match h : infer n Γ t with
  | none => isFalse ((infer_eq_none_iff n Γ t).mp h)
  | some A => isTrue ⟨A, infer_sound h⟩

end Lemmatheca.TypeTheory.SystemF
