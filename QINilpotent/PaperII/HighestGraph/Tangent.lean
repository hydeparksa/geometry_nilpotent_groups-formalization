module

public import QINilpotent.PaperII.HighestGraph.Action

/-! At the highest line the tangent directions are the first lowered space and the line itself. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}
namespace Frame
variable (f : Frame P U q) (d : Data M D α U) (h : Summit M D μ x) (t : μ (coroot α) = q)

theorem tangent (m : a ∈ P.k) : ∃ (u : U) (s : ℝ), ⁅a,f.p⁆ = ⁅f.F u,f.p⁆ + s • f.p := by
  let Z : Submodule ℝ E :=
    { carrier := {a | ∃ (u : U) (s : ℝ), ⁅a,f.p⁆ = ⁅f.F u,f.p⁆ + s • f.p}
      zero_mem' := ⟨0,0,by simp⟩
      add_mem' := by
        rintro a b ⟨u,s,r⟩ ⟨v,t,l⟩
        exact ⟨u+v,s+t,by rw [add_lie,r,l,map_add,add_lie,add_smul,add_add_add_comm]⟩
      smul_mem' := by
        rintro t a ⟨u,s,r⟩
        exact ⟨t • u,t*s,by rw [smul_lie,r,map_smul,smul_lie,smul_add,mul_smul]⟩ }
  exact f.total Z
    (fun u => ⟨u,0,by simp⟩)
    (fun u => ⟨0,0,by simp [f.kill]⟩)
    (fun u v => ⟨0,_,by rw [f.weight,map_zero,zero_lie,zero_add]⟩) m

theorem on_top (m : a ∈ P.k) : ∃ (u : U) (s : ℝ),
    (f.equiv d h t (d.lower u x + s • x)).val = ⁅a,f.p⁆ := by
  obtain ⟨u,s,z⟩ := f.tangent m
  exact ⟨u,s,by rw [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,f.lower,f.top,z]⟩

end Frame

end QINilpotent.PaperII.RankOne
