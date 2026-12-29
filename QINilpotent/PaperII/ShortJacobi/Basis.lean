module

public import QINilpotent.PaperII.ShortJacobi.Norm

/-! The half-identity cancels each diagonal sum against twice its cross term, so the cyclic sum vanishes on an orthonormal basis. -/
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
include d

open Contraction
variable (q : μ (coroot α) = 4) (g : Reversal M J)
include q g

theorem cancellation (e : Resolution M E) (b : OrthonormalBasis κ ℝ V) (u : V) :
    ∑ j, ∑ k, piece (r M J u (b j) (b k)) (r M J (b j) (b k) u) = 0 := by
  simp only [Contraction.piece,Finset.sum_add_distrib,← Finset.mul_sum,square g e b,
    one_index g d.closed d.polar e b]
  rw [Finset.sum_comm (f := fun j i =>
      ⟪r M J u (b j) (J (E i (b j))),((E i)†) u⟫),
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [two_indices g d.closed d.polar e b (e.mem i),
    d.half e q g ((stable_alg d.closed d.polar).derived_stable (e.mem i)),
    smul_apply,real_inner_smul_left]
  ring

theorem basis_jacobi (b : OrthonormalBasis κ ℝ V) (i j k : κ) :
    r M J (b i) (b j) (b k) + r M J (b j) (b k) (b i) + r M J (b k) (b i) (b j) = 0 := by
  obtain ⟨E,e⟩ := resolution M
  exact vanish (fun i j k => r M J (b i) (b j) (b k))
    (fun i => d.cancellation q g e b (b i)) i j k

end Context

end QINilpotent.PaperII.Spherical
