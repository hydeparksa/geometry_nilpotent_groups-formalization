module

public import QINilpotent.PaperII.ShortSlice.Symbol

/-! Stability under the full cochain differential. Removing one slot and applying its symbol preserves the sum of all the heights. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}


namespace Parameters
variable (d : Parameters M D α U)

theorem ascend (k : ℕ) (g : Alt U W k) (h : g ∈ d.space ρ ν k) :
    Exterior.d (d.R ρ) d.bracket k g ∈ d.space ρ ν (k+1) := by
  constructor
  · intro r v p
    rw [Exterior.d,LinearMap.comp_apply,Exterior.alt_apply]
    apply Submodule.sum_mem
    intro j _
    rw [← Int.cast_smul_eq_zsmul ℝ]
    apply Submodule.smul_mem
    rw [Fin.sum_univ_succAbove r j,add_comm]
    exact d.symbol_weight h (p j) (fun l => p (j.succAbove l)) _
  intro A a v
  change ρ.act A _ = _
  rw [Exterior.d,LinearMap.comp_apply,Exterior.alt_apply,Exterior.alt_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,d.symbol_equivariant h a]
  rfl

end Parameters

end QINilpotent.PaperII.Short
