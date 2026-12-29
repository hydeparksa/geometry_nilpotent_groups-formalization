module

public import QINilpotent.PaperII.Generic.Block
public import QINilpotent.PaperII.Generic.Test
public import QINilpotent.PaperII.RowCriterion.Eligible

/-! One generic projection works almost everywhere on the whole
source of an embedding. The row criterion therefore supplies a
dense family of good rotations. -/
@[expose] public section
namespace QINilpotent.PaperII.Generic
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace N] [IsIsometricSMul N N] {k l : ℝ≥0}
    {a : E ≃ₗ[ℝ] E} {U : N ≃* N}
    {T : Submodule ℝ E} {J : Subgroup (E ≃ₗ[ℝ] E)}

theorem rotated (H : Stratified e D i c) (K : Stratified d D' j c')
    (μ : Measure G) [IsHaarMeasure μ] (l : LocallyLipschitz f) (w : extendsBlock K.horizontal a U) :
    ∀ᵐ x ∂μ, plane H K (U ∘ f) x = push (operator a) (plane H K f x) := by
  obtain ⟨_,t⟩ := K.horizontal.proj_lip
  have p : Flow.Graded d j d j U.toMonoidHom a.toLinearMap := ⟨w.1.cont,w.2⟩
  have e : K.horizontal.p ∘ (U ∘ f) = operator a ∘ (K.horizontal.p ∘ f) :=
    funext fun x => p.horizontal K K (f x)
  filter_upwards [Admissible.chain H μ (t.locallyLipschitz.comp l)
    (operator a).differentiable] with x q
  rw [ContinuousLinearMap.fderiv] at q
  rw [plane,e,q,LinearMap.range_comp]
  rfl

section Rows

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {F : G → G} {g : G → E} {u : G → d.Parameters} {s : Set G}
    {S : Finset d.indices}
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {K : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    {π : N →* G} {f : G → N} {k l : ℝ≥0}

theorem available_rotations (l : LocallyLipschitz f) (p : Flow.Graded e i e' j π (proj d 0))
    (cJ : ClosedGroup J) (r : J ≤ fullGroup K.horizontal)
    (b : ∀ a : d.indices, d.part a.val ≠ ⊥ → Pass d H μ a)
    (h : ∀ᵐ x ∂μ, plane H K f x ∈ orbit (MatrixGroup.K J) (d.row 0)) :
    MatrixGroup.principal (MatrixGroup.K J) ⊆ closure (rotations H K μ f π (proj d 0)) := by
  let : MeasurableSpace (d.row 0 →L[ℝ] E) := borel (d.row 0 →L[ℝ] E)
  have : BorelSpace (d.row 0 →L[ℝ] E) := ⟨rfl⟩
  obtain ⟨_,t⟩ := K.horizontal.proj_lip
  have m := (block_measurable e i (t.continuous.comp l.continuous)).measurable
  refine (transverse_dense cJ.closed_K m h).trans (closure_mono ?_)
  rintro A ⟨q,y⟩
  obtain ⟨a,g,rfl⟩ := principal_sub _ q
  obtain ⟨U,w⟩ := r (K_le J g)
  have u : Flow.Graded e' j e' j U.toMonoidHom a.toLinearMap := ⟨w.1.cont,w.2⟩
  obtain ⟨_,z⟩ := RowCriterion.lip K K u
  have v : LocallyLipschitz (U ∘ f) := z.locallyLipschitz.comp l
  obtain ⟨P,s,k⟩ := eligible H K p v b (by
    filter_upwards [h,y,rotated H K μ l w] with x hx kx eq
    rw [eq]
    refine ⟨?_,kx⟩
    obtain ⟨B,hB,fB⟩ := hx
    rw [← fB,← push_mul]
    exact ⟨_,principal_mono (K_le J) (principal_mul q hB),rfl⟩)
  exact ⟨a,U,P,s,rfl,w,k⟩

theorem on_embedding (u : LipschitzWith k f) (z : AntilipschitzWith l f)
    (p : Flow.Graded e i e' j π (proj d 0))
    (cJ : ClosedGroup J) (r : J ≤ fullGroup K.horizontal)
    (b : ∀ a : d.indices, d.part a.val ≠ ⊥ → Pass d H μ a)
    (h : ∀ᵐ x ∂μ, plane H K f x ∈ orbit (MatrixGroup.K J) (d.row 0)) :
    ∃ S, Parallel H K μ f S :=
  red_planes u z ⟨(d.row 0).norm_starProjection_apply_le,
    fun x => ((d.row 0).mem_iff_norm_starProjection x).symm⟩ rfl h
    (available_rotations u.locallyLipschitz p cJ r b h)

end Rows

end QINilpotent.PaperII.Generic
