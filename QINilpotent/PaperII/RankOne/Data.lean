module

public import QINilpotent.PaperII.DerivedSplit.Conclusion
public import QINilpotent.PaperII.Koszul.Cancellation

/-! Paper II §14. Euclidean coordinates on the single negative root space. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

structure Data (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (α : T →ₗ[ℝ] ℝ)
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    extends Chamber M D where
  single : positive M D = {α}
  reduced : Strings.Reduced M α
  lower : U →ₗ[ℝ] (V →L[ℝ] V)
  range : LinearMap.range lower = rootSpace M T (-α)
  inner : ∀ u v, dot α (lower u) (lower v) = ⟪u,v⟫

theorem coordinates {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (b : InnerProductSpace.Core ℝ E) :
    ∃ f : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗ[ℝ] E,
      ∀ u v, b.inner (f u) (f v) = ⟪u,v⟫ := by
  let _ : InnerProductSpace.Core ℝ E := b
  let _ : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd:=b)
  let _ : InnerProductSpace ℝ E :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  let f := (stdOrthonormalBasis ℝ E).repr.symm
  exact ⟨f.toLinearEquiv,f.inner_map_map⟩

theorem data (c : Chamber M D) (s : positive M D = {α}) (r : Strings.Reduced M α) :
    Nonempty (Data M D α (EuclideanSpace ℝ (Fin (finrank ℝ (rootSpace M T (-α)))))) := by
  let Z := rootSpace M T (-α)
  have a : α ≠ 0 := ne_of_positive (G:=M) (D:=D) (by rw [s]; exact Set.mem_singleton _)
  obtain ⟨f,h⟩ := coordinates (parameterCore M a)
  refine ⟨⟨c,s,r,Z.subtype.comp f.toLinearMap,?_,h⟩⟩
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,
    Submodule.map_top,Submodule.range_subtype]

namespace Data

variable (d : Data M D α U)
include d

theorem pos : α ∈ positive M D := by rw [d.single]; exact Set.mem_singleton _

theorem ne : α ≠ 0 := ne_of_positive d.pos

theorem member (u : U) : d.lower u ∈ rootSpace M T (-α) := by
  rw [← d.range]
  exact ⟨u,rfl⟩

theorem upper (u : U) : (d.lower u)† ∈ rootSpace M T α := by
  have t := d.torus.adj_root d.closed d.polar (d.member u)
  rwa [neg_neg] at t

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
  Set.mem_singleton_iff.mp (d.single ▸ d.toChamber.positive_shift a d.pos :
    (mem_Mstar.mp a).1.twist α ∈ ({α} : Set _))

end Data

end QINilpotent.PaperII.RankOne
