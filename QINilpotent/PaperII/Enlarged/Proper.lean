module

public import QINilpotent.PaperII.Enlarged.Dimensions

/-! A single mixed derivative witnesses properness and separates distinct parameters. -/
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

include h

theorem mixed_ne (p : 2 < μ (coroot α)) (a : ⟪u,v⟫ = 0) (m : u ≠ 0) (n : v ≠ 0) :
    d.lower u (d.lower v x) ≠ 0 := by
  intro e
  have t := d.second_raising h u u v
  rw [e,map_zero,a,zero_smul,add_zero,mul_zero,zero_smul,add_zero] at t
  have r := (smul_eq_zero.mp t.symm).resolve_left (sub_pos.mpr p).ne'
  have r' := (smul_eq_zero.mp r).resolve_left (mt (inner_self_eq_zero (𝕜 := ℝ)).mp m)
  exact n (d.lowerOne_injective h (by linarith) (show d.lowerOne x v = d.lowerOne x 0 by
    rw [map_zero]; exact r'))

theorem detects [FiniteDimensional ℝ U] (p : 2 < μ (coroot α)) (a : 1 < finrank ℝ U)
    (m : u ≠ 0) : ∃ v, ⟪u,v⟫ = 0 ∧ d.lower u (d.lower v x) ≠ 0 := by
  have e := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton m] at e
  have n : (ℝ ∙ u)ᗮ ≠ ⊥ := by
    intro k
    rw [k,Submodule.finrank_eq_zero.mpr rfl] at e
    omega
  obtain ⟨v,f,g⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have t := Submodule.mem_orthogonal_singleton_iff_inner_right.mp f
  exact ⟨v,t,d.mixed_ne h p t m g⟩

theorem enlarged_proper [FiniteDimensional ℝ U] (p : 2 < μ (coroot α))
    (a : 1 < finrank ℝ U) (b : OrthonormalBasis I ℝ U) : d.enlarged b x ≠ ⊤ := by
  obtain ⟨u,n⟩ := d.parameter
  obtain ⟨v,f,g⟩ := d.detects h p a (u := u) (by intro z; simp [z] at n)
  intro k
  have t : d.lower u (d.lower v x) ∈ d.enlarged b x := by rw [k]; trivial
  obtain ⟨y,e,s,q⟩ := (d.mem_enlarged b).mp t
  apply g
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nth_rw 1 [q]
  rw [inner_add_left,real_inner_smul_left,d.tangent_orth h e,real_inner_comm _ (d.shell b x),
    d.shell_mixed h b f,mul_zero,add_zero]

end Data

end QINilpotent.PaperII.RankOne
