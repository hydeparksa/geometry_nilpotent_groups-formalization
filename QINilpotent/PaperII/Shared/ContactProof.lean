module

public import QINilpotent.PaperII.Shared.CurveVelocity

/-! Derivation of red:contact from the product formula. Differentiability
of the first projection on typical parameters of each line suffices.
No differentiability theorem for maps between groups is used here. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open MeasureTheory
variable [LocallyCompactSpace G] [FiniteDimensional ℝ V] [IsIsometricSMul G G]
    [IsTopologicalGroup G] {R : Triple V Z} {F : G → G}

theorem productLaw.relative_local (law : productLaw C R) (hf : LipschitzWith K F) :
    LocallyLipschitz (fun x => coords C (x⁻¹ * F x)) := by
  have eq : (fun x => coords C (x⁻¹ * F x)) =
      (fun x => bch R (-coords C x) (coords C (F x))) := by
    funext x
    rw [law,law.inv]
  rw [eq]
  exact (bch_smooth R).locallyLipschitz.comp
    (law.local.neg.prodMk (law.local.comp hf.locallyLipschitz))

omit [LocallyCompactSpace G] [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem path_lip (P : Horizontal e D V) (x : G) (v : V) :
    ∃ K, LipschitzWith K (path P x v) :=
  ⟨_, (isometry_mul_left x).lipschitzWith.comp ((P.lines ⊤).lip ⟨v,Submodule.mem_top⟩)⟩

omit [IsTopologicalGroup G] in
theorem productLaw.contact_ae (law : productLaw C R) (hf : LipschitzWith K F)
    (x : G) (v : V) :
    ∀ᵐ t : ℝ, contactAt R (fun g => P.p (F g) - P.p g)
      (fun g => S.read (g⁻¹ * F g)) (fun g => C.z (g⁻¹ * F g)) (path P x v) v t := by
  obtain ⟨_,hp⟩ := P.proj_lip
  obtain ⟨_,hc⟩ := path_lip P x v
  apply (hp.comp (hf.comp hc)).ae_differentiableAt_real.mono
  intro t ht
  let c := F ∘ path P x v
  let y := deriv (P.p ∘ c) t
  have h := law.relative_velocity x v (hf.comp hc) (y := y) ht.hasDerivAt
  have eq (s : ℝ) : (coords C ((path P x v s)⁻¹ * c s)).1 =
      P.p (c s) - P.p (path P x v s) := by
    change P.p _ = _
    rw [P.add,P.inv,neg_add_eq_sub]
  refine ⟨y-v,?_,fun a => ?_,?_⟩
  · change HasDerivAt (fun s => P.p (c s) - P.p (path P x v s)) (y-v) t
    simp only [← eq]
    exact h.p
  · have d := (ContinuousLinearMap.apply ℝ Z a).hasFDerivAt.comp_hasDerivAt t h.w
    change HasDerivAt _
      (-R.T a v (P.p (c t) - P.p (path P x v t)) +
       (1/2 : ℝ) • R.T a (P.p (c t) - P.p (path P x v t)) (y-v)) t
    rw [← eq]
    exact d
  · change HasDerivAt _ (_ - (1/2 : ℝ) • _ + (1/12 : ℝ) •
      R.T (P.p (c t) - P.p (path P x v t)) (P.p (c t) - P.p (path P x v t)) (y-v)) t
    rw [← eq]
    exact h.z

theorem local_ac {W : Type*} [NormedAddCommGroup W] (f : ℝ → W)
    (hf : LocallyLipschitz f) (t : ℝ) : AbsolutelyContinuousOnInterval f 0 t := by
  obtain ⟨_,h⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := 0) (b := t))
  exact h.absolutelyContinuousOnInterval

variable [MeasurableSpace G] (μ : Measure G)

theorem productLaw.contact_map (law : productLaw C R) (lip : LipschitzWith K F) :
    ContactLines μ P R (fun g => P.p (F g) - P.p g)
      (fun g => S.read (g⁻¹ * F g)) (fun g => C.z (g⁻¹ * F g)) := by
  have rel := law.relative_local lip
  have snd := (ContinuousLinearMap.snd ℝ V ((V →L[ℝ] Z) × Z)).lipschitzWith.locallyLipschitz.comp rel
  have z : LocallyLipschitz (fun x => C.z (x⁻¹ * F x)) :=
    (ContinuousLinearMap.snd ℝ (V →L[ℝ] Z) Z).lipschitzWith.locallyLipschitz.comp snd
  have w (a : V) : LocallyLipschitz (fun x => S.read (x⁻¹ * F x) a) :=
    (ContinuousLinearMap.apply ℝ Z a).lipschitzWith.locallyLipschitz.comp
      ((ContinuousLinearMap.fst ℝ (V →L[ℝ] Z) Z).lipschitzWith.locallyLipschitz.comp snd)
  refine ⟨fun a => (w a).continuous,?_,z.continuous,?_,
    fun v => Eventually.of_forall fun x => law.contact_ae lip x v⟩
  · intro a v
    apply Eventually.of_forall
    intro x
    obtain ⟨_,h⟩ := path_lip P x v
    exact local_ac _ ((w a).comp h.locallyLipschitz)
  · intro v
    apply Eventually.of_forall
    intro x
    obtain ⟨_,h⟩ := path_lip P x v
    exact local_ac _ (z.comp h.locallyLipschitz)

theorem productLaw.contact (law : productLaw C R) (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) (u : G) :
    ContactLines μ P R (displacement P B u) (S.w B u) (C.relative B u) :=
  law.contact_map μ (hf.comp ((isometry_mul_left u).lipschitzWith.comp hi))

end QINilpotent.PaperII
