module

public import QINilpotent.PaperII.ShortWall.Root

/-! Pull a bracket back to the face by differentiating in the transposed direction and then projecting. Both discarded summands vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System (fullGroup H.horizontal) T R}
    {b : R} {A : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ}

theorem projection (d : Loss.System (fullGroup H.horizontal) T R) (x y : V) :
    extend H (d.row 0).starProjection (e.ad (i x) (i y)) =
      e.ad (i ((d.row 0).starProjection x)) (i ((d.row 0).starProjection y)) := by
  have p := extend_lift H (projection_limit d.exposed d.torus.toCommuting)
  exact (p.generator x _).trans (by rw [p.first]; rfl)

theorem Leader.projection (f : Leader e i d Y b γ A) (p : 0 < d.height b) :
    ∃ B : L →L[ℝ] L, discarded e i d b ≤ B.toLinearMap.ker ∧
      ∀ z, ∀ v ∈ d.row 0, B (e.ad (i z) (i v)) =
        e.ad (i ((d.row 0).starProjection ((A†) z))) (i v) := by
  obtain ⟨D,a⟩ := acts_of_alg (d.torus.adj_root d.closed d.polar f.root).1
  let P := (d.row 0).starProjection
  let B := (extend H P).comp D
  have t (z v) : B (e.ad (i z) (i v)) = e.ad (i (P ((A†) z))) (i (P v)) +
      e.ad (i (P z)) (i (P ((A†) v))) := by
    rw [show B = (extend H (d.row 0).starProjection).comp D from rfl,ContinuousLinearMap.comp_apply,
      a,map_add,Short.projection d,Short.projection d]
  have u (z) (v) (m : v ∈ d.row 0) : B (e.ad (i z) (i v)) =
      e.ad (i (P ((A†) z))) (i v) := by
    rw [t,f.killed p m,show P v = v from Submodule.starProjection_eq_self_iff.mpr m,
      map_zero,map_zero,map_zero,add_zero]
  refine ⟨B,sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_),u⟩
  · rintro _ ⟨z,m,v,n,rfl⟩
    have q : P ((A†) z) = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
      intro w r
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact m _ (d.first_row f.mem.1.1 r)
    change B (e.ad (i z) (i v)) = 0
    rw [u _ _ n,q,map_zero,map_zero]
    rfl
  rintro _ ⟨z,m,v,n,rfl⟩
  have q : P z = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr m
  have r : P v = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr n
  change B (e.ad (i z) (i v)) = 0
  rw [t,q,r,map_zero,map_zero,map_zero,zero_add]
  rfl

end QINilpotent.PaperII.Short
