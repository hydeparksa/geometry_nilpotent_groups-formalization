module

public import QINilpotent.PaperII.RankFixed.Euler
public import QINilpotent.PaperII.ShortExterior.Euler

/-! Paper II §23. Euclidean coordinates on the entire lowering algebra, including the double root. The root space metric is the unscaled Frobenius product. -/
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
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


structure Parameters (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α : T →ₗ[ℝ] ℝ)
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] extends Chamber M D where
  single : nodes M D = {α}
  lower : U →ₗ[ℝ] (V →L[ℝ] V)
  range : LinearMap.range lower = lowering M D
  inner : ∀ u v, frob (lower u) (lower v) = ⟪u,v⟫

theorem parameters (c : Chamber M D) (s : nodes M D = {α}) :
    Nonempty (Parameters M D α (EuclideanSpace ℝ (Fin (finrank ℝ (lowering M D))))) := by
  obtain ⟨f,h⟩ := RankOne.coordinates (frobCore (lowering M D))
  refine ⟨⟨c,s,(lowering M D).subtype.comp f.toLinearMap,?_,h⟩⟩
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,
    Submodule.map_top,Submodule.range_subtype]

namespace Parameters
variable (d : Parameters M D α U)

include d

theorem node : α ∈ nodes M D := by rw [d.single]; exact Set.mem_singleton _

theorem pos : α ∈ positive M D := d.node.1

theorem ne : α ≠ 0 := ne_of_positive d.pos

theorem member (u : U) : d.lower u ∈ lowering M D := by rw [← d.range]; exact ⟨u,rfl⟩

theorem alg_mem (u : U) : d.lower u ∈ alg M := raising_le _ _ (d.member u)

theorem upper (u : U) : (d.lower u)† ∈ alg M :=
  raising_le _ _ (d.torus.adj_lowering d.closed d.polar (d.member u))

theorem injective : Function.Injective d.lower := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u e
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [← d.inner,e,map_zero]

theorem in_derived : (coroot α).val ∈ derived (alg M) := by
  obtain ⟨X,hx,nx⟩ := mem_adjointWeights.mp d.pos.2
  exact Submodule.smul_mem _ (factor α)⁻¹ (sharp_derived d.torus d.closed d.polar hx nx)

theorem fixes (a : A ∈ operators (Mstar M D)) : (mem_Mstar.mp a).1.twist α = α :=
  Set.mem_singleton_iff.mp (d.single ▸ FaceOrbit.node d.toChamber a d.node :
    (mem_Mstar.mp a).1.twist α ∈ ({α} : Set _))

end Parameters

end QINilpotent.PaperII.Short
