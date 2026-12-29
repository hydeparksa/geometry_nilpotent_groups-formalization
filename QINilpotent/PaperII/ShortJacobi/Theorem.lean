module

public import QINilpotent.PaperII.ShortJacobi.Basis

/-! Paper II §24, Jacobi on three horizontal vectors. Trilinearity extends the identity from a basis. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule

namespace Context
variable (d : Context M Y μ α x)

theorem cyclic_extension (b : OrthonormalBasis κ ℝ V)
    (a : ∀ i, r M J (b i) u v + r M J u v (b i) + r M J v (b i) u = 0)
    (w : V) : r M J u v w + r M J v w u + r M J w u v = 0 := by
  let F : V →ₗ[ℝ] V := (r M J u v).toLinearMap +
    (ContinuousLinearMap.apply ℝ V u).toLinearMap.comp (r M J v) +
    (ContinuousLinearMap.apply ℝ V v).toLinearMap.comp ((r M J).flip u)
  have f : F = 0 := by
    refine b.toBasis.ext (fun i => ?_)
    change r M J u v (b i) + r M J v (b i) u + r M J (b i) u v = 0
    rw [add_comm _ (r M J (b i) u v),← add_assoc,a]
  exact LinearMap.congr_fun f w

include d in
theorem jacobi (q : μ (coroot α) = 4) (g : Reversal M J) (u v w : V) :
    r M J u v w + r M J v w u + r M J w u v = 0 := by
  let b := stdOrthonormalBasis ℝ V
  apply cyclic_extension b _ w
  intro i
  apply cyclic_extension b _ v
  intro j
  apply cyclic_extension b _ u
  exact fun k => d.basis_jacobi q g b k j i

end Context

end QINilpotent.PaperII.Spherical
