module

public import QINilpotent.PaperII.RankOne.Weights

/-! Differentiate chamber equivariance to evaluate the skew term in the mixed commutator. -/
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

variable [FiniteDimensional ℝ U]

theorem infinitesimal (h : f ∈ d.space ρ ν k) (u v : U) (r : Fin k → U) :
    ρ.d (rotation α (d.lower u) (d.lower v)) (f r) =
      ∑ j, f (Function.update r j (Koszul.spin u v (r j))) := by
  let L := rotation α (d.lower u) (d.lower v)
  let a (t : ℝ) := d.change (flow L t) ∘ r
  let s (j : Fin k) := Koszul.spin u v (r j)
  let F : ContinuousMultilinearMap ℝ (fun _ : Fin k => U) W :=
    ⟨f.toMultilinearMap,multi_cont _⟩
  have p : HasDerivAt a s 0 := hasDerivAt_pi.mpr fun j => d.change_deriv u v (r j)
  have e : a 0 = r := by funext j; simp [a,flow_unit,d.change_one]
  have t := (F.hasFDerivAt (a 0)).comp_hasDerivAt 0 p
  rw [e,ContinuousMultilinearMap.linearDeriv_apply] at t
  apply (Detection.vector_deriv ρ L (f r)).unique
  apply t.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  have m : L ∈ skewCentraliser M T :=
    Strings.neutral d.toChamber d.ne (d.member u) (d.member v)
  exact h.2 _ (connected_chamber d.closed D (connected_flow d.closed ⟨L,m⟩ t)) r

theorem mixed (h : f ∈ d.space ρ ν k) :
    Mixed (d.X ρ) (d.R ρ) ((ν + k • α) (coroot α)) f := by
  intro u v r
  have t := d.infinitesimal h u v r
  rw [Strings.rotation,map_sub,ρ.d_br d.closed (d.upper u).1 (d.member v).1,br_eq,map_smul,
    sub_apply,smul_apply,mem_weight_rep.mp (h.1 r) (coroot α),
    d.inner,real_inner_comm] at t
  rw [← t,add_comm,sub_add_cancel]
  rfl

end Data

end QINilpotent.PaperII.RankOne
