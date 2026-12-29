module

public import QINilpotent.PaperII.Pfaffian.Transform

/-! Represent a closed form in the transpose-compatible metric on homogeneous homology. A single detecting cycle proves that the representing vector is non-zero. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] 

namespace Bridge
variable (b : Bridge H ρ n j) (f : Form L (n+1))

include b in
theorem represents (p : Forms.Closed e f) {C : Chain L (n+1)}
    (m : C ∈ cycles e D n j) (a : C f ≠ 0) : ∃ z, z ≠ 0 ∧ ∀ y, ⟪z,y⟫ = b.repr y f := by
  let l : W →ₗ[ℝ] ℝ :=
    { toFun := fun y => b.repr y f
      map_add' := fun x y => by rw [map_add,add_apply]
      map_smul' := fun s x => by rw [map_smul,smul_apply]; rfl }
  let z := (InnerProductSpace.toDual ℝ W).symm l.toContinuousLinearMap
  have t (y) : ⟪z,y⟫ = b.repr y f := InnerProductSpace.toDual_symm_apply
  refine ⟨z,fun h => a ?_,t⟩
  have k : C - b.repr (b.proj C) ∈ cycles e D n j := (cycles e D n j).sub_mem
    (x := C) (y := b.repr (b.proj C)) m (b.cycle (b.proj C))
  have g : b.proj (C - b.repr (b.proj C)) = 0 := by
    rw [map_sub b.proj C (b.repr (b.proj C)),b.section_eq,sub_self]
  obtain ⟨B,r⟩ := (b.exact _ k).mp g
  have u := DFunLike.congr_fun r f
  rw [boundary_apply,show ce e f = 0 from p,map_zero,sub_apply,← t,h,inner_zero_left,sub_zero] at u
  exact u.symm

theorem dual_action (p : ∀ y, ⟪z,y⟫ = b.repr y f) (a : X ∈ operators (fullGroup H.horizontal))
    (l : ∀ y, pushChain (extend H X) _ (b.repr y) f = r * b.repr y f) :
    ρ.act (X†) z = r • z := by
  have g (y : W) : ⟪ρ.act (X†) z - r • z,y⟫ = 0 := by
    rw [inner_sub_left,ρ.adj,ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,p,p,
      b.act _ a,l,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp (g _))

end Bridge

end QINilpotent.PaperII.RankOne
