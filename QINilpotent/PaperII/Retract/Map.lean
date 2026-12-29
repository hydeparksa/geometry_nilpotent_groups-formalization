module

public import QINilpotent.PaperII.Retract.Product

/-! A graded Lie homomorphism acts on homogeneous cycles and
boundaries, including when source and target have different dimensions. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {G' M W : Type*} [Group G'] [MetricSpace G'] [IsTopologicalGroup G']
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {d : ExpChart G' M} {f : W →ₗ[ℝ] M} {D' : Dilations G'} {c' : ℕ}
    {R : L →L[ℝ] M} {J : Stratified d D' f c'}

structure GradedMap (e : ExpChart G L) (D : Dilations G) (d : ExpChart G' M)
    (D' : Dilations G') (R : L →L[ℝ] M) : Prop where
  lie : ∀ x y, R (e.ad x y) = d.ad (R x) (R y)
  scale : ∀ ⦃r : ℝ⦄, 0 < r → ∀ x, D'.linear d r (R x) = R (D.linear e r x)

noncomputable def along (R : L →L[ℝ] M) (n : ℕ) :
    Chain L n →ₗ[ℝ] Chain M n where
  toFun x := x.comp (ContinuousAlternatingMap.compContinuousLinearMapCLM R)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem along_apply (R : L →L[ℝ] M) (x : Chain L n) (α : Form M n) :
    along R n x α = x (α.compContinuousLinearMap R) := rfl

namespace GradedMap

variable (h : GradedMap e D d D' R)
include h

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem weight {x : Chain L n} (hx : chainWeight e D j x) :
    chainWeight d D' j (along R n x) := by
  intro r hr α
  have eq : (α.compContinuousLinearMap (D'.linear d r)).compContinuousLinearMap R =
      (α.compContinuousLinearMap R).compContinuousLinearMap (D.linear e r) := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,h.scale hr]
  rw [along_apply,eq,along_apply]
  exact hx _ hr _

theorem boundary (H : Stratified e D i c) (J : Stratified d D' f c') (x : Chain L (n+1)) :
    boundaryMap J n (along R (n+1) x) = along R n (boundaryMap H n x) := by
  apply ContinuousLinearMap.ext
  intro α
  rw [boundary_apply,along_apply,along_apply,boundary_apply,ce_pull_between H J h.lie]

theorem cycle (H : Stratified e D i c) (J : Stratified d D' f c')
    {x : Chain L (n+1)} (a : x ∈ cycles e D n j) : along R (n+1) x ∈ cycles d D' n j := by
  refine ⟨(cycle_iff J).mpr ?_,h.weight a.2⟩
  rw [h.boundary H J,(cycle_iff H).mp a.1,map_zero]

theorem boundaries_map {x : Chain L (n+1)} (a : x ∈ boundaries H n j) :
    along R (n+1) x ∈ boundaries J n j := by
  obtain ⟨y,hy,rfl⟩ := boundaries_iff.mp a
  exact boundaries_iff.mpr ⟨_,h.weight hy,h.boundary H J y⟩

end GradedMap

end QINilpotent.PaperII.Retract
