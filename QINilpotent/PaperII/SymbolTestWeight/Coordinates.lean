module

public import QINilpotent.PaperII.SymbolTestWeight.Dual

/-! Contraction written in a homogeneous frame. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

namespace Frame
variable (f : Frame H Y μ)

theorem dual_sum (α : L →L[ℝ] ℝ) :
    ∑ k, α (f.basis k) • f.dual k = α := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply]
  have z := congrArg α (f.basis.sum_repr x)
  rw [map_sum] at z
  refine Eq.trans ?_ z
  refine Finset.sum_congr rfl fun k _ => ?_
  change α (f.basis k) • (f.basis.repr x k) = α _
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem cap_sum (α : L →L[ℝ] ℝ) (B : Chain L (n+1)) :
    cap α n B = ∑ k, α (f.basis k) • cap (f.dual k) n B := by
  let c : (L →L[ℝ] ℝ) →ₗ[ℝ] Chain L n := {
    toFun := fun β => cap β n B
    map_add' := fun a b => cap_add a b B
    map_smul' := fun r a => cap_scale r a B }
  have eq := congrArg c (f.dual_sum α)
  rw [map_sum] at eq
  refine eq.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact map_smul c _ _

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem vertical (H : Stratified e D i c) (a : k ≠ 0) (t : x ∈ stratum e i k) :
    H.first x = 0 := by
  apply H.injective
  rw [H.incl_first,H.layer_zero a t,map_zero]

end Frame

end SymbolTest

end QINilpotent.PaperII
