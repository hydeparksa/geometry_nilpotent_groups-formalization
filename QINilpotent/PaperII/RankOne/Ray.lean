module

public import QINilpotent.PaperII.RankOne.Weights

/-! In rank one the parameter raisings and the full chamber group suffice for the ray test. -/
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
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}

namespace Data
variable (d : Data M D α U)

structure Peak (ρ : Rep M W) (ν : T →ₗ[ℝ] ℝ) (z : W) : Prop where
  nonzero : z ≠ 0
  eigen : z ∈ weight (ρ.axis T) ν
  fixed : ∀ A ∈ operators (Mstar M D), ρ.act A z = z
  kills : ∀ u, d.R ρ u z = 0

theorem upper_eq (h : X ∈ rootSpace M T β) (p : 0 < β D) :
    ∃ u, (d.lower u)† = X := by
  by_cases n : X = 0
  · exact ⟨0,by rw [map_zero,map_zero,n]⟩
  have t := d.torus.adj_root d.closed d.polar h
  have a : β ∈ positive M D := ⟨p,mem_adjointWeights.mpr ⟨_,t,
    fun k => n (ContinuousLinearMap.adjoint.injective (k.trans (map_zero _).symm))⟩⟩
  rw [d.single,Set.mem_singleton_iff] at a
  rw [a,← d.range] at t
  obtain ⟨u,e⟩ := t
  exact ⟨u,by rw [e,ContinuousLinearMap.adjoint_adjoint]⟩

theorem ray (a : d.Peak ρ ν z) : Ray ρ D ν (‖z‖⁻¹ • z) := by
  refine ⟨?_,Submodule.smul_mem _ _ a.eigen,?_,?_⟩
  · have h := norm_pos_iff.mpr a.nonzero
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
  · intro X h
    rw [map_smul]
    suffices ρ.d X z = 0 by rw [this,smul_zero]
    induction h using raising_induction with
    | mem β p X h =>
      obtain ⟨u,rfl⟩ := d.upper_eq h p
      exact a.kills u
    | zero => rw [map_zero]; rfl
    | add X Y _ _ r s => rw [map_add,add_apply,r,s,zero_add]
  intro X hx
  apply Detection.kills_of_constant
  intro t
  rw [map_smul,a.fixed _ (connected_chamber d.closed D (connected_flow d.closed ⟨X,hx⟩ t))]

theorem nonnegative (a : d.Peak ρ ν z) : NonnegativeOn ρ (‖z‖⁻¹ • z) D M := by
  intro A h _
  rw [map_smul,a.fixed _ h]
  exact real_inner_self_nonneg

end Data

end QINilpotent.PaperII.RankOne
