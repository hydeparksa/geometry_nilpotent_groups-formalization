module

public import QINilpotent.PaperII.WallSpectrum.Raising

/-! For positive loss the weight stabiliser in the chamber group is the root stabiliser. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}
    {ρ : Rep (fullGroup H.horizontal) W} {z : W}

def Fixed (ρ : Rep M W) (Y : T) (α : T →ₗ[ℝ] ℝ) (z : W) : Prop :=
  ∀ X, ∀ b : X ∈ operators (Mstar M Y), (mem_Mstar.mp b).1.twist α = α → ρ.act X z = z

theorem Fixed.skew (f : Fixed ρ Y α z) (hx : X ∈ skewCentraliser (fullGroup H.horizontal) T) :
    ρ.d X z = 0 := by
  apply Detection.kills_of_constant
  intro t
  have b := DoubleWall.connected_flow (closed_full H) (⟨X,hx⟩ : skewCentraliser _ _) t
  obtain ⟨k,g⟩ := DoubleWall.connected_mem b
  exact f _ (DoubleWall.connected_chamber (closed_full H) Y b) (g.trivial k α)

namespace Setting

variable (d : Setting H Y μ α θ)
include d

theorem stabiliser (hk : 0 < k) (b : X ∈ operators (Mstar (fullGroup H.horizontal) Y)) :
    (mem_Mstar.mp b).1.twist (lossWeight μ α j k) = lossWeight μ α j k ↔
      (mem_Mstar.mp b).1.twist α = α := by
  let a := (mem_Mstar.mp b).1
  have f : a.twist μ = μ := FaceOrbit.fixes d.toGenerated b
  have eq : a.twist (lossWeight μ α j k) = (j:ℝ) • a.twist μ - (k:ℝ) • a.twist α := rfl
  change a.twist _ = _ ↔ a.twist α = α
  rw [eq,f,lossWeight,sub_right_inj]
  exact ⟨fun h => smul_right_injective _ (by positivity : (k:ℝ) ≠ 0) h,
    congrArg ((k:ℝ) • ·)⟩

theorem nonnegative (hk : 0 < k) (hz : z ∈ weight (ρ.axis T) (lossWeight μ α j k))
    (f : Fixed ρ Y α z) : NonnegativeOn ρ (‖z‖⁻¹ • z) Y (fullGroup H.horizontal) := by
  intro X b _
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  by_cases e : (mem_Mstar.mp b).1.twist (lossWeight μ α j k) = lossWeight μ α j k
  · rw [f X b ((d.stabiliser hk b).mp e)]
    exact real_inner_self_nonneg
  · exact (Rep.orthogonal_weights d.torus (Ne.symm e) hz
      (Rep.twist d.torus d.closed (mem_Mstar.mp b).1 hz)).ge

end Setting

end QINilpotent.PaperII.WallSpectrum
