module

public import QINilpotent.PaperII.SymplecticAction.Flows

/-! The inverse symplectic bivector is fixed by all three simple raisings. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six (fullGroup H.horizontal) Y μ α β γ x P Q R)
include d

theorem raise_first (t : ℝ) :
    Bivector.Carries (extend H (flow (P†) t)) (i ∘ vectors x P Q R) 1 := by
  have w := adj_alg d.frame.closed d.frame.polar d.one.1.1
  intro n C
  exact Bivector.first (t := t) (w₀ := i ∘ vectors x P Q R)
    (A := extend H (flow (P†) t))
    (flow_at H w d.Pup0 t)
    (flow_pair H w d.turn0.1 d.Pup0 t)
    (flow_at H w d.Pup2 t)
    (flow_at H w d.Pup3 t)
    (flow_at H w d.Pup4 t)
    (flow_pair H w d.turn4.1 d.Pup4 t) C

theorem raise_second (t : ℝ) :
    Bivector.Carries (extend H (flow (Q†) t)) (i ∘ vectors x P Q R) 1 := by
  have w := adj_alg d.frame.closed d.frame.polar d.two.1.1
  intro n C
  exact Bivector.second (t := t) (w₀ := i ∘ vectors x P Q R)
    (A := extend H (flow (Q†) t))
    (flow_at H w d.Qup0 t)
    (flow_at H w d.Qup1 t)
    (flow_pair H w d.turn1.1 d.Qup1 t)
    (flow_at H w d.Qup3 t)
    (flow_pair H w d.turn3.1 d.Qup3 t)
    (flow_at H w d.Qup5 t) C

theorem raise_third (t : ℝ) :
    Bivector.Carries (extend H (flow (R†) t)) (i ∘ vectors x P Q R) 1 := by
  have w := adj_alg d.frame.closed d.frame.polar d.three.1.1
  intro n C
  exact Bivector.third (t := t) (w₀ := i ∘ vectors x P Q R)
    (A := extend H (flow (R†) t))
    (flow_at H w d.Rup0 t)
    (flow_at H w d.Rup1 t)
    (flow_at H w d.Rup2 t)
    (flow_pair H w d.turn2.1 d.Rup2 t)
    (flow_at H w d.Rup4 t)
    (flow_at H w d.Rup5 t) C

end Six

end QINilpotent.PaperII.Higher
