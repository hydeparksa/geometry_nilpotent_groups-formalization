module

public import QINilpotent.PaperII.ShortVector.Relations
public import QINilpotent.PaperII.LightTrace.VectorEntries
public import QINilpotent.PaperII.LightTrace.Traceless

/-! The two smallest even strings have explicit matrix targets. A null vector satisfies the cubic relation in the off-diagonal model, and its symmetric square satisfies the quadratic relation in the traceless model. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {I : Type} [DecidableEq I] [Fintype I] {s : OrthogonalModel.Signs ℝ I} {t₀ i₀ : I}
open OrthogonalModel LightFrame SymbolLoss
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Plane s t₀ i₀ U) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (q : Descent.{0} H Y μ)

theorem vector_cubic (u : U) : ⁅p.vector.p,⁅p.vector.p,⁅p.vector.F u,p.vector.p⁆⁆⁆ = 0 := by
  have z : ⁅p.vector.F u,p.vector.p⁆ = (2:ℝ) • s.block (p.E u) := by
    change ⁅pad (p.F u),s.block _⁆ = _
    rw [s.pad_block (p.low u),p.F_top,map_smul]
  rw [z,lie_smul,lie_smul,p.first_double,smul_zero]

theorem symmetric_quadratic (u : U) : ⁅p.quartic.p,⁅p.quartic.F u,p.quartic.p⁆⁆ = 0 := by
  have z : ⁅p.quartic.F u,p.quartic.p⁆ = (2:ℝ) • p.sym 1 u := by
    change ⁅p.F u,s.tensor (ray t₀ i₀ 1) (ray t₀ i₀ 1)⁆ = _
    rw [s.tensor_lie (p.low u),p.F_top,s.smul_tensor,s.tensor_smul,add_comm,Plane.sym,smul_add]
  rw [z,lie_smul,p.sym_top,smul_zero]

include p d h q

theorem vector_forbidden (w : μ (coroot α) = 2) (full : SymbolLoss.Full H)
    (z : Cubic H Y μ) : False := by
  have a := p.signature.vector p.dimension
  exact PairModel.impossible p.vector d h w a s.block_brackets
    (q.cubic full z (PairModel.target p.vector d h w a)
      (PairModel.cubic p.vector d h w (vector_cubic p)))

theorem symmetric_forbidden (w : μ (coroot α) = 4) (z : SymbolLoss.Quadratic H Y μ) : False := by
  have a := p.signature.symmetric p.dimension
  exact PairModel.impossible p.quartic d h w a s.brackets
    (q.quadratic z (PairModel.target p.quartic d h w a)
      (PairModel.quadratic p.quartic d h w (symmetric_quadratic p)))

end QINilpotent.PaperII.Short
