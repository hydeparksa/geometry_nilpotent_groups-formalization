module

public import QINilpotent.PaperII.Representation.Ray

/-! A local linear condition in a representation extends to the
identity component, by stability of the local span under the generators. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}

theorem Rep.linear (ρ : Rep G W) (hg : ClosedGroup G) {N : Submodule ℝ (W →L[ℝ] W)}
    (m : ∀ᶠ B in 𝓝 1, B ∈ operators G → ρ.act B ∈ N) (a : A ∈ principal G) : ρ.act A ∈ N := by
  refine hg.linear_image ρ.act ?_ m a
  intro X x
  exact ⟨ρ.d X,fun B b t => by rw [ρ.mul b (hg.line x t),ρ.line hg x]⟩

theorem Rep.vector_linear (ρ : Rep G W) (hg : ClosedGroup G) {M : Submodule ℝ W}
    (m : ∀ᶠ B in 𝓝 1, B ∈ operators G → ρ.act B w ∈ M) (a : A ∈ principal G) : ρ.act A w ∈ M :=
  ρ.linear hg (N := M.comap (ContinuousLinearMap.apply ℝ W w).toLinearMap) m a

end QINilpotent.PaperII.Representation
