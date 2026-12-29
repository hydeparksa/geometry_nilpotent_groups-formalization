module

public import QINilpotent.PaperII.Envelope.Bracket

/-! Restriction in the ambient space. The bracket contraction of
a compact stabiliser element restricted to the wall gives a fixed
vector in the generated Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Envelope
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {A B P Q : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
open Stratified

theorem projection (a : X ∈ preserving E) (b : X† ∈ preserving E) :
    Commute X E.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  have n : X (v - E.starProjection v) ∈ Eᗮ := by
    intro w m
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.sub_starProjection_mem_orthogonal _) _ (b w m)
  have f := (Submodule.starProjection_apply_eq_zero_iff _).mpr n
  rw [map_sub,map_sub,Submodule.starProjection_eq_self_iff.mpr
    (a _ (E.starProjection_apply_mem v)),sub_eq_zero] at f
  exact f.symm

theorem adj_mem_stab (m : A ∈ operators (Face.stabiliser M E)) : A† ∈ operators (Face.stabiliser M E) := by
  obtain ⟨a,h,rfl⟩ := m
  rw [show (operator a)† = _ from h.1.2]
  exact mem_operators.mpr ((Face.stabiliser M E).inv_mem h)

theorem fixes (m : A ∈ operators (Face.stabiliser (fullGroup H.horizontal) E)) :
    Retract.extend H A (test e i (A*E.starProjection)) = test e i (A*E.starProjection) := by
  obtain ⟨a,v⟩ := member.mp m
  have t := projection v (member.mp (adj_mem_stab m)).2
  rw [← congruence (mem_K.mp a).1,← mul_assoc,mul_assoc A A,t.eq,
    ← mul_assoc,mul_assoc,K_mul_adj a,mul_one,t.eq]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem first (e : ExpChart G L) (i : V →ₗ[ℝ] L) (m : x ∈ E) :
    i x ∈ leafSpace e i E := mem_algebraSpan (mem_first_stratum e (i.comp E.subtype) ⟨x,m⟩)

omit [FiniteDimensional ℝ L] in
theorem lands (H : Stratified e D i c) (a : A ∈ preserving E) :
    test e i (A * E.starProjection) ∈ leafSpace e i E := by
  have t : E.starProjection† = E.starProjection := isSelfAdjoint_starProjection E
  have f : A * E.starProjection = A * E.starProjection * E.starProjection† := by
    rw [t,mul_assoc,E.isIdempotentElem_starProjection.eq]
  rw [f,test,transpose]
  apply Submodule.sum_mem
  intro j _
  exact closed_algebraSpan H.smooth (first e i (a _ (E.starProjection_apply_mem _)))
    (first e i (E.starProjection_apply_mem _))

end QINilpotent.PaperII.Envelope
