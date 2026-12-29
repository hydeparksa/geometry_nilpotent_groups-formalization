module

public import QINilpotent.PaperII.PlaneOrbit.Global

/-! Generic left translation puts any fixed orbit plane in the chart. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}
variable [FiniteDimensional ℝ U] {f : (V →L[ℝ] V) →L[ℝ] ℝ} {F' : (V →L[ℝ] V) →L[ℝ] U}

include h

theorem generic_enlarged (p : 0 < μ (coroot α)) (b : OrthonormalBasis I ℝ U)
    (m : E ∈ orbit M (d.enlarged b x)) :
    ∀ᶠ B in GenericFrame.generic M, ∃ u, push B E = d.translated b x u := by
  obtain ⟨A,k,rfl⟩ := m
  obtain ⟨a,_,rfl⟩ := principal_sub M k
  let f (B : V →L[ℝ] V) := lead x (B * operator a)
  have s : AnalyticOnNhd ℝ f univ := fun B _ =>
    ((lead x).analyticAt _).comp (analyticAt_id.mul analyticAt_const)
  have t : f (operator a⁻¹) ≠ 0 := by
    unfold f
    rw [inv_op,lead_one h]
    exact one_ne_zero
  obtain ⟨F,r⟩ := d.global_quotient h p b
  filter_upwards [GenericFrame.nonzero d.closed s (principal_inv k) t,GenericFrame.mem d.closed]
    with B g n
  exact ⟨_,(push_mul _ _ _).symm.trans (r _ (principal_mul n k) g)⟩

end Data

end QINilpotent.PaperII.RankOne
