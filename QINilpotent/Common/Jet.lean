module

public import QINilpotent.Common.Profile

/-! Taking a jet of an integral iteration amounts to iterating a new
smooth function with the same data. The initial value zero is preserved.
The jet order is unrestricted. -/
@[expose] public section
namespace QINilpotent.Profile
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

universe u
section Lift

variable {E Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : (E × Z) × W → Z}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {K : Set Y} {f : Y → W}

noncomputable def iterate (K : Set Y) (P : (E × Z) × W → Z) (f : Y → W) : ℕ → E → Z
  | 0, _ => 0
  | n+1, p => ∫ y in K, P ((p,iterate K P f n p),f y) ∂μ

abbrev Tangent (E Z : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := Z × (E →L[ℝ] Z)

noncomputable def prolong (a : E → Z) (x : E) : Tangent E Z := (a x,fderiv ℝ a x)

noncomputable def liftProfile (P : (E × Z) × W → Z)
    (q : (E × Tangent E Z) × W) : Tangent E Z :=
  let t := ((q.1.1,q.1.2.1),q.2)
  (P t,(partialF P t).comp ((ContinuousLinearMap.id ℝ E).prod q.1.2.2))

theorem smooth_graph : ContDiff ℝ ∞ (fun A : E →L[ℝ] Z => (ContinuousLinearMap.id ℝ E).prod A) := by
  have eq (A : E →L[ℝ] Z) : (ContinuousLinearMap.id ℝ E).prod A =
      ContinuousLinearMap.inl ℝ E Z + (ContinuousLinearMap.inr ℝ E Z).comp A := by
    ext x <;> simp
  simp_rw [eq]
  exact contDiff_const.add (contDiff_const.clm_comp contDiff_id)

theorem smooth_lift (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (liftProfile P) := by
  have proj : ContDiff ℝ ∞ (fun q : (E × Tangent E Z) × W => ((q.1.1,q.1.2.1),q.2)) :=
    (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).prodMk contDiff_snd
  exact (h.comp proj).prodMk (((smooth_partial h).comp proj).clm_comp
    (smooth_graph.comp contDiff_fst.snd.snd))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    (hK : IsCompact K) (hf : Continuous f) (h : ContDiff ℝ ∞ P)
include hK hf h

theorem smooth_iterate (n : ℕ) : ContDiff ℝ ∞ (iterate μ K P f n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    exact (smooth_integral μ hK hf h).comp (contDiff_id.prodMk ih)

theorem prolong_iterate (n : ℕ) :
    prolong (iterate μ K P f n) = iterate μ K (liftProfile P) f n := by
  induction n with
  | zero =>
    funext p
    simp [prolong,iterate]
  | succ n ih =>
    funext p
    let a := iterate μ K P f n
    let u := (p,a p)
    let T := (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ a p)
    let d := fun y => partialF P (u,f y)
    have hd : HasFDerivAt (fun z => (z,a z)) T p :=
      (hasFDerivAt_id p).prodMk ((smooth_iterate μ hK hf h n).differentiable (by simp) p).hasFDerivAt
    have dd : HasFDerivAt (iterate μ K P f (n+1)) ((∫ y in K, d y ∂μ).comp T) p :=
      by simpa only [iterate,Function.comp_def] using! (derivative μ hK hf h u).comp p hd
    have cd : Continuous d := (smooth_partial h).continuous.comp (continuous_const.prodMk hf)
    have hi : IntegrableOn d K μ := cd.continuousOn.integrableOn_compact hK
    have cj : Continuous (fun y => (d y).comp T) := cd.clm_comp continuous_const
    have hj : IntegrableOn (fun y => (d y).comp T) K μ :=
      cj.continuousOn.integrableOn_compact hK
    have eq : (∫ y in K, d y ∂μ).comp T = ∫ y in K, (d y).comp T ∂μ := by
      ext z
      rw [ContinuousLinearMap.integral_apply hj,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.integral_apply hi]
      rfl
    have c0 : Continuous (fun y => P (u,f y)) := h.continuous.comp (continuous_const.prodMk hf)
    rw [prolong,dd.fderiv,eq,iterate,iterate,← ih]
    exact (integral_pair (c0.continuousOn.integrableOn_compact hK) hj).symm



end Lift

variable {E Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Iterating the pair of a function and its derivative records all
derivatives through a fixed order, with some repeated entries. -/
inductive IsJet (E Z : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    {T : Type u} → [NormedAddCommGroup T] → [NormedSpace ℝ T] → ((E → Z) → E → T) → Prop
  | base : IsJet E Z id
  | next {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T] {J : (E → Z) → E → T}
      (h : IsJet E Z J) : IsJet E Z (prolong ∘ J)

variable {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T] {J : (E → Z) → E → T}

theorem IsJet.congr (h : IsJet E Z J) {a b : E → Z} {x : E} (he : a =ᶠ[𝓝 x] b) :
    J a =ᶠ[𝓝 x] J b := by
  induction h with
  | base => exact he
  | next _ ih =>
    filter_upwards [ih,ih.fderiv (𝕜 := ℝ)] with y hy hd
    exact Prod.ext hy hd

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : (E × Z) × W → Z}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {K : Set Y}

theorem IsJet.finite (h : IsJet E Z J) : FiniteDimensional ℝ T := by
  induction h with
  | base => infer_instance
  | next _ ih => have := ih; infer_instance

theorem IsJet.represent (hK : IsCompact K) (hp : ContDiff ℝ ∞ P) (h : IsJet E Z J) :
    ∃ B : (E × T) × W → T, ContDiff ℝ ∞ B ∧
      ∀ f : Y → W, Continuous f → ∀ n : ℕ, J (iterate μ K P f n) = iterate μ K B f n := by
  induction h with
  | base => exact ⟨P,hp,fun _ _ _ => rfl⟩
  | next h ih =>
    obtain ⟨Q,hq,eq⟩ := ih
    have := h.finite
    refine ⟨liftProfile Q,smooth_lift hq,fun f hf n => ?_⟩
    rw [Function.comp_apply,eq f hf n,prolong_iterate μ hK hf hq]

end QINilpotent.Profile
