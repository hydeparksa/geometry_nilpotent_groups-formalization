module

public import QINilpotent.PaperII.Face.TopWeight

/-! Paper II, Corollary red:top. A fixed class on the highest
subalgebra yields a growing non-negative homology coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

theorem top_test (p : PolarGroup (fullGroup H.horizontal))
    (iM : NormalBetween (fullGroup H.horizontal) M) (t : Torus (fullGroup H.horizontal) T)
    (reg : Regular (fullGroup H.horizontal) Y) (sep : Separates Y (hWeights T))
    (b : TopWeight Y μ) (z : ∃ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) ∧ μ Z ≠ 0)
    (h : LeafClass H M (hSpace T μ)) : positiveTest H M := by
  have f := expose_singleton b sep
  have s := exposed_split f t
  rw [face_singleton] at s
  obtain ⟨n,j,x,m⟩ := h.witness s
  obtain ⟨W,ng,ip,fd,σ,q,d⟩ := words_exist e i c
  have a := carried p d iM.upper m
  have l := top_leading t Y a
  have w := leading_nonnegative t (closed_full H) a l (top_protects _ _ a.positive)
  rw [← face_singleton μ] at a
  have y := leading_ray t (closed_full H) p iM.toIntermediate f (refines_self _ _) a l
  exact ray_test p iM (tested p d n j) t reg y w (scaled_positive m.positive z)

open MeasureTheory Measure NNReal Energy

variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include vol

theorem red_top (p : PolarGroup (fullGroup H.horizontal))
    (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) (iM : NormalBetween (fullGroup H.horizontal) M)
    (t : Torus (fullGroup H.horizontal) T) (reg : Regular (fullGroup H.horizontal) Y)
    (sep : Separates Y (hWeights T)) (b : TopWeight Y μ)
    (z : ∃ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) ∧ μ Z ≠ 0)
    (h : LeafClass H M (hSpace T μ)) {B : G ≃ G} {r l : ℝ≥0}
    (hf : LipschitzWith r B) (hb : LipschitzWith l B.symm) (hc : cosetBlocks vol H.horizontal M B) :
    gradedAffine D B :=
  red_test vol p hi nz iM (.inr (top_test p iM t reg sep b z h)) hf hb hc

end QINilpotent.PaperII.Face
