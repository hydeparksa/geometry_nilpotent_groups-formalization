module

public import QINilpotent.PaperII.ShortPair.Stable
public import QINilpotent.PaperII.ShortLeaves.Contact
public import QINilpotent.PaperII.ShortProbes.Observations

/-! First use of short:K on a loss whose predecessors vanish on the current sheet. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open ShortDirectional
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
    {t : d.indices} {A : Set G}

def Clear (d : Loss.System J T W) (u : d.Parameters) (t : d.indices) :=
  ∀ s : d.indices, d.height s.val < d.height t.val → u s = 0

theorem Clear.read {u : d.Parameters} (h : Clear d u t) (v : d.row 0) :
    (d.row t.val).starProjection (d.graph u v.val - v.val) = (u t).val v.val := by
  have b : d.below (d.height t.val) u = 0 :=
    (d.below_eq (w := 0) h).trans (map_zero _)
  have f : d.graph u v.val = NormedSpace.exp (d.total u) v.val := by
    change NormedSpace.exp (d.total u) ((d.row 0).starProjection v.val) = _
    rw [Submodule.starProjection_eq_self_iff.mpr v.property]
  rw [map_sub,f,d.short_tri u t v.property,b,NormedSpace.exp_zero,
    show (1 : V →L[ℝ] V) v.val = v.val from rfl,add_sub_cancel_right]

namespace Projected

noncomputable def row (t : d.indices) := (d.row t.val).starProjection ∘ P.g

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem row_local (t : d.indices) : LocallyLipschitz (P.row t) :=
  (d.row t.val).starProjection.lipschitzWith.locallyLipschitz.comp P.g_local

theorem row_diff (t : d.indices) :
    ∀ᵐ x ∂μ, x ∈ P.s → Clear d (P.u x) t → ∀ v, diff e i (P.row t) x v =
      (P.u x t).val (H.pansuBlock P.F x v).val := by
  filter_upwards [P.relative,Admissible.chain H μ P.g_local (d.row t.val).starProjection.differentiable]
    with x k r m z v
  rw [ContinuousLinearMap.fderiv] at r
  rw [row,r,LinearMap.comp_apply,k m]
  exact z.read _

theorem select_first (y : ShortDirectional.Irreducible (images d t.val))
    (m : A ⊆ P.s) (l : Law H μ P.F A) (c : Contributes μ e D P.F A)
    (z : ∀ᵐ x ∂μ, x ∈ A → Clear d (P.u x) t) :
    ∃ U ⊆ A, Law H μ P.F U ∧ Contributes μ e D P.F U ∧
      ∀ᵐ x ∂μ, x ∈ U → ∀ v, diff e i (P.row t) x v ∈ common (images d t.val) := by
  obtain ⟨_,h⟩ := P.bounds
  obtain ⟨_,k⟩ := P.global
  have p : condition H μ P.F A (P.row t) (images d t.val) := by
    intro v
    filter_upwards [P.row_diff t,z] with x f w a
    rw [f (m a) (w a),H.block_cofactor P.F_lip]
    refine ⟨signed e D P.F x • (P.u x t).val,Submodule.smul_mem _
      _ (d.part_le _ (P.u x t).property),?_⟩
    exact (map_smul (P.u x t).val (signed e D P.F x) v.val).symm
  obtain ⟨U,u,f,r,_,a⟩ := selection (ShortDirectional.restrict m l.measurable P.area) (P.row_local t)
    l c k (fun x => (Submodule.norm_starProjection_apply_le _ _).trans (h x).1) y p
  exact ⟨U,u,f,r,a⟩

end Projected

end QINilpotent.PaperII.Short
