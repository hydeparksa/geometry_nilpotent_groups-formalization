module

public import QINilpotent.PaperII.SymplecticAction.Raise

/-! The possible central bracket has the same transformation law as the opposite pairs. -/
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

noncomputable def centre (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x : V)
    (P Q R : V →L[ℝ] V) := e.ad (i x) (i (P (Q (R (Q (P x))))))

variable (d : Six (fullGroup H.horizontal) Y μ α β γ x P Q R)
include d

theorem central : centre e i x P Q R ∈ stratum e (i.comp (piece μ {α,β,γ}).subtype) 1 :=
  mem_next_stratum (⟨_,d.in_piece 0⟩ : piece μ {α,β,γ})
    (mem_first_stratum e (i.comp (piece μ {α,β,γ}).subtype) ⟨_,d.in_piece 5⟩)

theorem raisings (z : e.ad (i x) (i (Q (R (Q (P x))))) = 0)
    (δ) (b : δ ∈ ({α,β,γ} : Set _)) :
    ∃ X, UnitLowering (fullGroup H.horizontal) δ X ∧ ∀ t,
      Bivector.Carries (extend H (flow (X†) t)) (i ∘ vectors x P Q R) 1 ∧
      extend H (flow (X†) t) (centre e i x P Q R) = centre e i x P Q R := by
  rcases b with rfl|rfl|rfl
  · have w := adj_alg d.frame.closed d.frame.polar d.one.1.1
    refine ⟨_,d.one,fun t => ⟨d.raise_first t,?_⟩⟩
    rw [centre,flow_ad H w,flow_at H w d.Pup0,flow_pair H w d.turn4.1 d.Pup4,
      map_add,map_smul,z,smul_zero,add_zero]
  · have w := adj_alg d.frame.closed d.frame.polar d.two.1.1
    refine ⟨_,d.two,fun t => ⟨d.raise_second t,?_⟩⟩
    rw [centre,flow_ad H w,flow_at H w d.Qup0,flow_at H w d.Qup5]
  have w := adj_alg d.frame.closed d.frame.polar d.three.1.1
  refine ⟨_,d.three,fun t => ⟨d.raise_third t,?_⟩⟩
  rw [centre,flow_ad H w,flow_at H w d.Rup0,flow_at H w d.Rup5]

end Six

end QINilpotent.PaperII.Higher
