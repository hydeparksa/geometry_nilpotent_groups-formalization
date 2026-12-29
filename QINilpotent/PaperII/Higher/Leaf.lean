module

public import QINilpotent.PaperII.Higher.Letters

/-! From simple horizontal words to the Lie algebra of the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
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
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem shifted (Z : T) (b : ℕ) :
    shift μ b Z ∈ operators (fullGroup H.horizontal) := by
  rw [shift,← one_mul (flow _ _),← smul_mul_assoc]
  exact operators_mul (scalar_blocks H _ (Real.exp_pos _))
    (f.closed.line (f.torus.le Z.property) _)

theorem signed_first (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (s : Signs (fullGroup H.horizontal) μ J X b Z) (m : y ∈ piece μ J) :
    i y ∈ signedSpan (extend H X) (extend H (shift μ b Z)) := by
  have p := extend_lift H (subset_closure (mem_K.mp s.compact).1)
  have q := extend_lift H (subset_closure (f.shifted Z b))
  suffices piece μ J ≤ (signedSpan (extend H X) (extend H (shift μ b Z))).comap i from this m
  refine f.piece_le a ?_
  intro ν y w
  obtain ⟨k,g,l⟩ := s.letter w
  refine joint.inside ⟨k,?_,?_⟩
  · change (extend H X).toLinearMap (i y) = _
    rw [p.first,g,map_smul]
  rw [Cut.mem_eig]
  change (extend H (shift μ b Z)).toLinearMap (i y) = _
  rw [q.first,Cut.mem_eig.mp l,map_smul]

theorem signed_face (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (s : Signs (fullGroup H.horizontal) μ J X b Z) :
    leafSpace e i (piece μ J) ≤ signedSpan (extend H X) (extend H (shift μ b Z)) := by
  have p := extend_lift H (subset_closure (mem_K.mp s.compact).1)
  have q := extend_lift H (subset_closure (f.shifted Z b))
  exact iSup_le (stratum_le (fun y => f.signed_first a s y.property)
    (fun y _ h => signed_ad (p.bracket H) (q.bracket H) (f.signed_first a s y.property) h))

end Frame

end QINilpotent.PaperII.Higher
