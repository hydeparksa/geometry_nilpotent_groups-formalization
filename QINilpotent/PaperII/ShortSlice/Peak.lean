module

public import QINilpotent.PaperII.ShortSlice.Ascent
public import QINilpotent.PaperII.ShortSlice.Bright
public import QINilpotent.PaperII.ShortSlice.Descent

/-! A nonvanishing coefficient at positive total weight produces a highest ray. The transpose ranges over every raising, including the double root. -/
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

structure Peak (ρ : Rep M W) (ν : T →ₗ[ℝ] ℝ) (z : W) : Prop where
  nonzero : z ≠ 0
  eigen : z ∈ weight (ρ.axis T) ν
  fixed : ∀ A ∈ operators (Mstar M D), ρ.act A z = z
  kills : ∀ u, d.R ρ u z = 0

theorem ray (a : d.Peak ρ ν z) : Ray ρ D ν (‖z‖⁻¹ • z) := by
  refine ⟨?_,Submodule.smul_mem _ _ a.eigen,?_,?_⟩
  · have h := norm_pos_iff.mpr a.nonzero
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
  · intro X h
    rw [map_smul]
    suffices ρ.d X z = 0 by rw [this,smul_zero]
    have t := d.torus.adj_raising d.closed d.polar h
    rw [← d.range] at t
    obtain ⟨u,hu⟩ := t
    have q := a.kills u
    rwa [d.R_apply,hu,ContinuousLinearMap.adjoint_adjoint] at q
  intro X hx
  apply Detection.kills_of_constant
  intro t
  rw [map_smul,a.fixed _ (connected_chamber d.closed D (connected_flow d.closed ⟨X,hx⟩ t))]

theorem nonnegative (a : d.Peak ρ ν z) : NonnegativeOn ρ (‖z‖⁻¹ • z) D M := by
  intro A h _
  rw [map_smul,a.fixed _ h]
  exact real_inner_self_nonneg


theorem peak_of_sum [FiniteDimensional ℝ U] (p : 0 < ν (coroot α))
    (nz : alternating (d.space ρ ν) ≠ 0) : ∃ z, d.Peak ρ ν z := by
  obtain ⟨b,r,h⟩ := d.basis
  obtain ⟨m,a⟩ := axes M T
  have t : Exterior.Test b d.bracket (d.X ρ) (d.R ρ) (d.space ρ ν) :=
    ⟨d.compatible ρ,d.descend b h,d.ascend,fun _ _ g =>
      Exterior.closed (d.triangle a b h ρ) (d.bright a b h p g)⟩
  obtain ⟨f,hf,nf,k⟩ := t.detect nz
  let v : Fin 0 → U := Fin.elim0
  refine ⟨f v,?_,?_,?_,k v⟩
  · intro j
    apply nf
    apply AlternatingMap.ext
    intro w
    rw [Subsingleton.elim w v]
    exact j
  · have e := hf.1 (fun _ => 0) v (fun j => Fin.elim0 j)
    simpa only [Finset.univ_eq_empty,Finset.sum_empty,zero_smul,add_zero] using e
  intro A h
  exact (hf.2 A h v).trans (congrArg f (Subsingleton.elim _ _))

end Parameters

end QINilpotent.PaperII.Short
