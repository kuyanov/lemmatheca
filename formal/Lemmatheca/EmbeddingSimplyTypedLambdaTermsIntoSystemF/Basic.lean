import Lemmatheca.BetaReductionAndTypePreservationInSystemF.Basic
import Lemmatheca.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms.Reduction
import Lemmatheca.TypeCheckingExplicitlyTypedSystemF.Basic
import Lemmatheca.TypeCheckingAnnotatedSimplyTypedLambdaTerms.Basic

/-! The literal atom-and-arrow annotated fragment of the actual System F syntax.
Old atoms become free type positions, so context and annotation bounds are explicit. -/
namespace Lemmatheca.TypeTheory.SystemF.STLCEmbedding

/-- A source atom is the free type position with the same index. -/
def embedTy : STLC.Ty → Ty
  | .atom i => .var i
  | .arrow A B => .arr (embedTy A) (embedTy B)

/-- Term constructors and indices are retained; written types are translated. -/
def embed : STLC.Raw → Raw
  | .var i => .var i
  | .lam A t => .lam (embedTy A) (embed t)
  | .app f a => .app (embed f) (embed a)

def embedCtx (Γ : STLC.Ctx) : Ctx := Γ.map embedTy

/-- Universal types fail, including when they occur inside an arrow child. -/
def readTy : Ty → Option STLC.Ty
  | .var i => some (.atom i)
  | .arr A B => do
      let A' ← readTy A
      let B' ← readTy B
      pure (.arrow A' B')
  | .all _ => none

/-- Read annotations too; both additional System F term constructors fail. -/
def read : Raw → Option STLC.Raw
  | .var i => some (.var i)
  | .lam A t => do
      let A' ← readTy A
      let t' ← read t
      pure (.lam A' t')
  | .app f a => do
      let f' ← read f
      let a' ← read a
      pure (.app f' a')
  | .typeLam _ => none
  | .typeApp _ _ => none

/-- Only translated annotations are constrained, not old term indices. -/
def AnnScoped : Nat → STLC.Raw → Prop
  | _, .var _ => True
  | n, .lam A t => Scoped n (embedTy A) ∧ AnnScoped n t
  | n, .app f a => AnnScoped n f ∧ AnnScoped n a

def annotationBound : STLC.Raw → Nat
  | .var _ => 0
  | .lam A t => max (embedTy A).scopeBound (annotationBound t)
  | .app f a => max (annotationBound f) (annotationBound a)

def contextBound : STLC.Ctx → Nat
  | [] => 0
  | A :: Γ => max (embedTy A).scopeBound (contextBound Γ)

theorem readTy_embed (A : STLC.Ty) : readTy (embedTy A) = some A := by
  induction A with
  | atom i => rfl
  | arrow A B ihA ihB => simp [embedTy, readTy, ihA, ihB]

theorem read_embed (t : STLC.Raw) : read (embed t) = some t := by
  induction t with
  | var i => rfl
  | lam A t ih => simp [embed, read, readTy_embed, ih]
  | app f a ihf iha => simp [embed, read, ihf, iha]

theorem readTy_eq_some_iff (U : Ty) (A : STLC.Ty) :
    readTy U = some A ↔ U = embedTy A := by
  constructor
  · intro h
    induction U generalizing A with
    | var i =>
      have hA : STLC.Ty.atom i = A := by simpa [readTy] using h
      subst A
      rfl
    | arr U V ihU ihV =>
      cases hU : readTy U with
      | none => simp [readTy, hU] at h
      | some B =>
        cases hV : readTy V with
        | none => simp [readTy, hU, hV] at h
        | some C =>
          have hA : STLC.Ty.arrow B C = A := by simpa [readTy, hU, hV] using h
          subst A
          exact congrArg₂ Ty.arr (ihU B hU) (ihV C hV)
    | all U ih => simp [readTy] at h
  · rintro rfl
    exact readTy_embed A

theorem read_eq_some_iff (v : Raw) (t : STLC.Raw) :
    read v = some t ↔ v = embed t := by
  constructor
  · intro h
    induction v generalizing t with
    | var i =>
      have ht : STLC.Raw.var i = t := by simpa [read] using h
      subst t
      rfl
    | lam U v ih =>
      cases hU : readTy U with
      | none => simp [read, hU] at h
      | some A =>
        cases hv : read v with
        | none => simp [read, hU, hv] at h
        | some b =>
          have ht : STLC.Raw.lam A b = t := by simpa [read, hU, hv] using h
          subst t
          exact congrArg₂ Raw.lam ((readTy_eq_some_iff U A).mp hU) (ih b hv)
    | app f a ihf iha =>
      cases hf : read f with
      | none => simp [read, hf] at h
      | some f' =>
        cases ha : read a with
        | none => simp [read, hf, ha] at h
        | some a' =>
          have ht : STLC.Raw.app f' a' = t := by simpa [read, hf, ha] using h
          subst t
          exact congrArg₂ Raw.app (ihf f' hf) (iha a' ha)
    | typeLam v ih => simp [read] at h
    | typeApp v U ih => simp [read] at h
  · rintro rfl
    exact read_embed t

theorem embedTy_injective : Function.Injective embedTy := by
  intro A B h
  have hr := congrArg readTy h
  simpa only [readTy_embed, Option.some.injEq] using hr

theorem embed_injective : Function.Injective embed := by
  intro s t h
  have hr := congrArg read h
  simpa only [read_embed, Option.some.injEq] using hr

theorem annScoped_iff_bound (n : Nat) (t : STLC.Raw) :
    AnnScoped n t ↔ annotationBound t ≤ n := by
  induction t with
  | var i => simp [AnnScoped, annotationBound]
  | lam A t ih =>
    simp only [AnnScoped, annotationBound, Scoped.iff_scopeBound_le, ih, max_le_iff]
  | app f a ihf iha => simp only [AnnScoped, annotationBound, ihf, iha, max_le_iff]

theorem wf_embedCtx_iff_bound (n : Nat) (Γ : STLC.Ctx) :
    WF n (embedCtx Γ) ↔ contextBound Γ ≤ n := by
  induction Γ with
  | nil => simp [WF, embedCtx, contextBound]
  | cons A Γ ih =>
    simpa only [embedCtx, List.map_cons, WF, contextBound,
      Scoped.iff_scopeBound_le, max_le_iff] using and_congr Iff.rfl ih

theorem rawScoped_embed_iff (n k : Nat) (t : STLC.Raw) :
    RawScoped n k (embed t) ↔ STLC.Scoped k t ∧ AnnScoped n t := by
  induction t generalizing k with
  | var i => simp [embed, RawScoped, STLC.Scoped, AnnScoped]
  | lam A t ih =>
    simp only [embed, RawScoped, STLC.Scoped, AnnScoped, ih, and_left_comm]
  | app f a ihf iha =>
    simp only [embed, RawScoped, STLC.Scoped, AnnScoped, ihf, iha]
    tauto

/-- The displayed finite bound is a specified witness, with all larger arities. -/
theorem scope_at_max {n : Nat} (Γ : STLC.Ctx) (t : STLC.Raw)
    (hn : max (contextBound Γ) (annotationBound t) ≤ n) :
    WF n (embedCtx Γ) ∧ AnnScoped n t := by
  exact ⟨(wf_embedCtx_iff_bound n Γ).mpr (max_le_iff.mp hn).1,
    (annScoped_iff_bound n t).mpr (max_le_iff.mp hn).2⟩

/-- Exact optional outputs, including all failure branches, not just successful types. -/
theorem infer_embed (n : Nat) (Γ : STLC.Ctx) (t : STLC.Raw)
    (hΓ : WF n (embedCtx Γ)) (ht : AnnScoped n t) :
    infer n (embedCtx Γ) (embed t) = (STLC.infer Γ t).map embedTy := by
  induction t generalizing Γ with
  | var i =>
    rw [embed, infer, ite_eq_left ((wfTest_eq_true _ _).mpr hΓ)]
    simpa only [STLC.infer, embedCtx] using (List.getElem?_map (f := embedTy) (l := Γ) (i := i))
  | lam A t ih =>
    have hΓ' : WF n (embedCtx (A :: Γ)) := ⟨ht.1, hΓ⟩
    rw [embed, infer, ite_eq_left ((wfTest_eq_true _ _).mpr hΓ),
      ite_eq_left ((scopedTest_eq_true _ _).mpr ht.1)]
    change (infer n (embedCtx (A :: Γ)) (embed t)).map (Ty.arr (embedTy A)) = _
    rw [ih (A :: Γ) hΓ' ht.2, STLC.infer]
    cases STLC.infer (A :: Γ) t <;> rfl
  | app f a ihf iha =>
    rw [embed, infer, ite_eq_left ((wfTest_eq_true _ _).mpr hΓ), STLC.infer]
    rw [ihf Γ hΓ ht.1, iha Γ hΓ ht.2]
    cases hf : STLC.infer Γ f with
    | none => rfl
    | some T =>
      cases T with
      | atom i => rfl
      | arrow D B =>
        have heq : (STLC.infer Γ a).map embedTy = some (embedTy D) ↔
            STLC.infer Γ a = some D := by
          simpa only [Option.map_some] using
            (Option.map_inj_right (f := embedTy) (o := STLC.infer Γ a)
              (o' := some D) embedTy_injective)
        simp only [Option.map_some, embedTy]
        by_cases ha : STLC.infer Γ a = some D
        · simp [ha]
        · simp [ha, heq]

/-- The result U is arbitrary; being in the old type image is a conclusion. -/
theorem hasType_embed_iff (n : Nat) (Γ : STLC.Ctx) (t : STLC.Raw) (U : Ty)
    (hΓ : WF n (embedCtx Γ)) (ht : AnnScoped n t) :
    HasType n (embedCtx Γ) (embed t) U ↔
      ∃ A, U = embedTy A ∧ STLC.HasType Γ t A := by
  rw [← infer_eq_some_iff, infer_embed n Γ t hΓ ht]
  constructor
  · intro h
    obtain ⟨A, hA, hU⟩ := Option.map_eq_some_iff.mp h
    exact ⟨A, hU.symm, STLC.infer_sound hA⟩
  · rintro ⟨A, rfl, hA⟩
    rw [STLC.infer_complete hA]
    rfl

theorem check_embed (n : Nat) (Γ : STLC.Ctx) (t : STLC.Raw) (A : STLC.Ty)
    (hΓ : WF n (embedCtx Γ)) (ht : AnnScoped n t) :
    check n (embedCtx Γ) (embed t) (embedTy A) = STLC.check Γ t A := by
  have htyping : HasType n (embedCtx Γ) (embed t) (embedTy A) ↔ STLC.HasType Γ t A := by
    rw [hasType_embed_iff n Γ t (embedTy A) hΓ ht]
    constructor
    · rintro ⟨B, hAB, hB⟩
      exact embedTy_injective hAB ▸ hB
    · intro hA
      exact ⟨A, rfl, hA⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [check_eq_true_iff, STLC.check_eq_true_iff] using htyping

theorem embed_rename (ρ : STLC.Ren) (t : STLC.Raw) :
    embed (STLC.rename ρ t) = Raw.rename ρ (embed t) := by
  induction t generalizing ρ with
  | var i => rfl
  | lam A t ih => simp only [STLC.rename, embed, Raw.rename, ih]
  | app f a ihf iha => simp only [STLC.rename, embed, Raw.rename, ihf, iha]

private theorem embed_liftSub (σ : STLC.Sub) :
    (fun i => embed (STLC.liftSub σ i)) = Raw.liftSub (fun i => embed (σ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact embed_rename Nat.succ (σ i)

/-- The map on the right is pointwise embedding of the actual old image map. -/
theorem embed_subst (σ : STLC.Sub) (t : STLC.Raw) :
    embed (STLC.subst σ t) = Raw.subst (fun i => embed (σ i)) (embed t) := by
  induction t generalizing σ with
  | var i => rfl
  | lam A t ih =>
    simp only [STLC.subst, embed, Raw.subst, ih, embed_liftSub]
  | app f a ihf iha => simp only [STLC.subst, embed, Raw.subst, ihf, iha]

private theorem embed_subst0 (t a : STLC.Raw) :
    embed (STLC.subst0 t a) = Raw.subst0 (embed t) (embed a) := by
  unfold STLC.subst0 Raw.subst0
  rw [embed_subst]
  congr 1
  funext i
  cases i <;> rfl

private theorem embed_beta {s t : STLC.Raw} (h : STLC.Beta s t) :
    Beta (embed s) (embed t) := by
  induction h with
  | beta A body arg =>
    simpa only [embed, embed_subst0] using
      (Beta.termBeta (A := embedTy A) (t := embed body) (a := embed arg))
  | lam A h ih => exact Beta.lam ih
  | appLeft a h ih => exact Beta.appL ih
  | appRight f h ih => exact Beta.appR ih

/-- One full step both stays in the literal image and reflects an old step. -/
theorem beta_from_embed_iff (s : STLC.Raw) (v : Raw) :
    Beta (embed s) v ↔ ∃ t, v = embed t ∧ STLC.Beta s t := by
  constructor
  · intro h
    induction s generalizing v with
    | var i => cases h
    | lam A b ih =>
      cases h with
      | lam hb =>
        obtain ⟨b', rfl, hb'⟩ := ih _ hb
        exact ⟨.lam A b', rfl, STLC.Beta.lam A hb'⟩
    | app f a ihf iha =>
      cases f with
      | var i =>
        cases h with
        | appL hf => cases hf
        | appR ha =>
          obtain ⟨a', rfl, ha'⟩ := iha _ ha
          exact ⟨.app (.var i) a', rfl, STLC.Beta.appRight (.var i) ha'⟩
      | lam A b =>
        cases h with
        | termBeta =>
          exact ⟨STLC.subst0 b a, (embed_subst0 b a).symm, STLC.Beta.beta A b a⟩
        | appL hf =>
          obtain ⟨f', rfl, hf'⟩ := ihf _ hf
          exact ⟨.app f' a, rfl, STLC.Beta.appLeft a hf'⟩
        | appR ha =>
          obtain ⟨a', rfl, ha'⟩ := iha _ ha
          exact ⟨.app (.lam A b) a', rfl, STLC.Beta.appRight (.lam A b) ha'⟩
      | app f b =>
        cases h with
        | appL hf =>
          obtain ⟨f', rfl, hf'⟩ := ihf _ hf
          exact ⟨.app f' a, rfl, STLC.Beta.appLeft a hf'⟩
        | appR ha =>
          obtain ⟨a', rfl, ha'⟩ := iha _ ha
          exact ⟨.app (.app f b) a', rfl, STLC.Beta.appRight (.app f b) ha'⟩
  · rintro ⟨t, rfl, h⟩
    exact embed_beta h

/-- Directed finite reduction; no conversion or confluence premise is imported. -/
theorem betaStar_from_embed_iff (s : STLC.Raw) (v : Raw) :
    Relation.ReflTransGen Beta (embed s) v ↔
      ∃ t, v = embed t ∧ STLC.BetaSteps s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨s, rfl, .refl⟩
    | tail h step ih =>
      obtain ⟨u, rfl, hu⟩ := ih
      obtain ⟨t, rfl, ht⟩ := (beta_from_embed_iff _ _).mp step
      exact ⟨t, rfl, hu.tail ht⟩
  · rintro ⟨t, rfl, h⟩
    induction h with
    | refl => exact .refl
    | tail h step ih => exact ih.tail (embed_beta step)

end Lemmatheca.TypeTheory.SystemF.STLCEmbedding
