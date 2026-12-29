module

public import QINilpotent.PaperI.FreeModel.Lift
public import QINilpotent.PaperI.StationaryVelocity.Rigidity
public import QINilpotent.PaperI.CoarseMetric.Isomorphism

/-! Integrate a Lie algebra isomorphism by exponentiating its graph. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped Pointwise ContDiff
open Mark Cuts Geometry

variable {G H L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {c m : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)

/-- Smoothness in both of the specified global exponential charts. -/
def SmoothIso (e : ExpChart G L) (d : ExpChart H M) (f : G ≃ₜ* H) : Prop :=
  ContDiff ℝ ∞ (fun x => d.exp.symm (f (e.exp x))) ∧
  ContDiff ℝ ∞ (fun y => e.exp.symm (f.symm (d.exp y)))

theorem integrate :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ B : L ≃ₗ⁅ℝ⁆ M, ∃ f : G ≃ₜ* H, SmoothIso e d f ∧ ∀ x, f (e.exp x) = d.exp (B x) := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ _ _ B
  let A := B.toLinearEquiv.toLinearMap
  let U := Free.lengthen C (Nat.le_max_left c m)
  let V := Free.lengthen D (Nat.le_max_right c m)
  have closed : (U.pairChart V).closedUnder A.graph := by
    intro x hx y hy
    rw [U.pair_ad,LinearMap.mem_graph_iff]
    rw [LinearMap.mem_graph_iff] at hx hy
    change d.ad x.2 y.2 = A (e.ad x.1 y.1)
    rw [hx,hy]
    exact (B.map_lie _ _).symm
  have prod (x y : L) : d.product (B x,B y) = B (e.product (x,y)) :=
    (A.mem_graph_iff _).mp ((U.pair V).product_mem closed
      ((A.mem_graph_iff (x,B x)).mpr rfl) ((A.mem_graph_iff (y,B y)).mpr rfl))
  let J := B.toLinearEquiv.toContinuousLinearEquiv
  let f : G ≃ₜ* H := {
    toFun g := d.exp (J (e.exp.symm g))
    invFun h := e.exp (J.symm (d.exp.symm h))
    left_inv g := by simp
    right_inv h := by simp
    continuous_toFun := d.exp.continuous.comp (J.continuous.comp e.exp.symm.continuous)
    continuous_invFun := e.exp.continuous.comp (J.symm.continuous.comp d.exp.symm.continuous)
    map_mul' g h := by
      obtain ⟨x,rfl⟩ := e.exp.surjective g
      obtain ⟨y,rfl⟩ := e.exp.surjective h
      change d.exp (B (e.product (x,y))) = _
      rw [← prod,ExpChart.product,d.exp.apply_symm_apply,e.exp.symm_apply_apply,
        e.exp.symm_apply_apply]
      rfl }
  have eq (x : L) : f (e.exp x) = d.exp (B x) := by
    change d.exp (J (e.exp.symm _)) = _
    rw [e.exp.symm_apply_apply]
    rfl
  have rev (y : M) : f.symm (d.exp y) = e.exp (B.symm y) := by
    apply f.injective
    rw [eq,B.apply_symm_apply,f.apply_symm_apply]
  refine ⟨f,⟨?_,?_⟩,eq⟩
  · simp only [eq,d.exp.symm_apply_apply]
    exact J.contDiff
  · simp only [rev,e.exp.symm_apply_apply]
    exact J.symm.contDiff

end QINilpotent.PaperI.Scaling
