module

public import QINilpotent.PaperII.ShortLeaves.Project

/-! The regular part has non-zero signed image. No admissible part of non-zero signed image can have all its graph parameters zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)

namespace Projected

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem lip : LocallyLipschitz P.f := by
  obtain ⟨_,l⟩ := P.lipschitz
  exact l.locallyLipschitz

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem F_lip : LocallyLipschitz P.F := P.sheet.law.lip

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace N] in
theorem ref_lip : LocallyLipschitz (P.incl ∘ P.F) := by
  obtain ⟨_,l⟩ := RowCriterion.lip Q H P.inclusion
  exact l.locallyLipschitz.comp P.F_lip

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem w_local : LocallyLipschitz P.w := by
  have t := (Q.smooth.of_le (m := 1) (by simp)).locallyLipschitz.comp
    ((Q.log_local.comp P.ref_lip).neg.prodMk (Q.log_local.comp P.lip))
  simpa only [w,Function.comp_def,Pi.neg_apply,ExpChart.product,e'.neg,
    e'.exp.apply_symm_apply] using! t

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem g_local : LocallyLipschitz P.g := by
  rw [show P.g = Q.first.toContinuousLinearMap ∘ P.w from funext P.first |>.symm]
  exact Q.first.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp P.w_local

omit [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem reference :
    ∀ᵐ x ∂μ, ∀ v, diff e i (Q.horizontal.p ∘ (P.incl ∘ P.F)) x v =
      (H.pansuBlock P.F x v).val := by
  filter_upwards [H.ae_pansu μ P.F_lip] with x hx
  suffices q : diff e i (Q.horizontal.p ∘ (P.incl ∘ P.F)) x =
      (d.row 0).subtype.comp (H.pansuBlock P.F x) from fun v => LinearMap.congr_fun q v
  apply diff_at
  intro v
  have p := (d.row 0).subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (H.block_deriv hx v)
  simp only [Function.comp_def,P.inclusion.horizontal Q H]
  exact p

theorem relative :
    ∀ᵐ x ∂μ, x ∈ P.s → ∀ v, diff e i P.g x v =
      d.graph (P.u x) (H.pansuBlock P.F x v).val - (H.pansuBlock P.F x v).val := by
  obtain ⟨_,q⟩ := Q.horizontal.proj_lip
  have r : P.g = fun x => (Q.horizontal.p ∘ P.f) x - (Q.horizontal.p ∘ P.incl ∘ P.F) x :=
    funext fun _ => by simp only [Function.comp_apply,g,Q.horizontal.add,Q.horizontal.inv,neg_add_eq_sub]
  filter_upwards [P.reference,P.graph,diff_sub H μ (q.locallyLipschitz.comp P.lip)
    (q.locallyLipschitz.comp P.ref_lip)] with x w h k m v
  rw [r,k,LinearMap.sub_apply,w,h m]

theorem endleaf {A : Set G} (l : Law H μ P.F A) (n : Contributes μ e D P.F A)
    (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ P.s ∧ P.u x = 0) : False := by
  apply P.moved
  refine Short.endleaf (F := P.F) (Q := Q) P.lip P.embedding P.inclusion.cont P.ref_lip n l P.growth ?_
  filter_upwards [P.reference,P.graph,h] with x w k z m
  apply LinearMap.ext
  intro v
  rw [w,k (z m).1,(z m).2,Loss.System.graph,map_zero,NormedSpace.exp_zero,one_mul]
  exact Submodule.starProjection_eq_self_iff.mpr (Subtype.property _)

end Projected

end QINilpotent.PaperII.Short
