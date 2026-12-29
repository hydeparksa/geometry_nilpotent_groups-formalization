module

public import QINilpotent.PaperII.Higher.Outside

/-! Weights moved by the compact normaliser give zero coefficients. The other coefficients are positive. -/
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

def SeparatesNodes (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T)
    (J : Set (T →ₗ[ℝ] ℝ)) (ξ : T →ₗ[ℝ] ℝ) :=
  ∀ X, ∀ b : X ∈ operators (Mstar M Y), (mem_Mstar.mp b).1.twist ξ = ξ →
    ∀ α ∈ J, (mem_Mstar.mp b).1.twist α = α

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem vanishing_skew (m : X ∈ skewCentraliser (fullGroup H.horizontal) T) : X = 0 := by
  have t := m.1
  rw [f.split.centraliser] at t
  have s := f.torus.sym t
  have w := (f.closed.skew_iff.mp m.2).2
  apply (smul_eq_zero.mp (show (2:ℝ) • X = 0 by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (s.symm.trans w))).resolve_left
  norm_num

omit f in
theorem coefficient {ρ : Rep M W} {z : W} (t : Torus M T) (c : ClosedGroup M)
    (m : z ∈ weight (ρ.axis T) ν)
    (g : ∀ X, ∀ b : X ∈ operators (Mstar M Y),
      (mem_Mstar.mp b).1.twist ν = ν → ρ.act X z = z) :
    NonnegativeOn ρ (‖z‖⁻¹ • z) Y M := by
  intro X b _
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  by_cases u : (mem_Mstar.mp b).1.twist ν = ν
  · rw [g X b u]
    exact real_inner_self_nonneg
  exact (Rep.orthogonal_weights t (Ne.symm u) m (Rep.twist t c (mem_Mstar.mp b).1 m)).ge

theorem nonnegative (a : J ⊆ nodes (fullGroup H.horizontal) Y) (l : EvenLoss J ξ)
    (p : Even j) (t : SeparatesNodes (fullGroup H.horizontal) Y J ξ)
    (h : Words e i c σ q) {z : classes H q n j}
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ)) :
    NonnegativeOn (representation f.polar h n j) (‖z‖⁻¹ • z) Y (fullGroup H.horizontal) := by
  refine coefficient f.torus f.closed m ?_
  intro X b e
  let d := (mem_Mstar.mp b).1
  refine f.fixed_class a l p h m b (t _ b ?_)
  change (j:ℝ) • d.twist μ - d.twist ξ = _ at e
  rwa [show d.twist μ = μ from FaceOrbit.fixes f.toGenerated b,sub_right_inj] at e

end Frame

end QINilpotent.PaperII.Higher
