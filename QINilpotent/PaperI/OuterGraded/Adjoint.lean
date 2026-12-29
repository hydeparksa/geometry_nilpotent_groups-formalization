module

public import QINilpotent.PaperI.OuterGraded.Extend

/-! The ambient adjoint action induces the outer action on the intrinsic graded ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c) [FiniteDimensional ℝ L]
    {J : Subgroup G} {U : Submodule ℝ L} (mJ : e.matches J U) (hu : e.ideal U)
    (P : Split (restrict C mJ))

noncomputable def act (hu : e.ideal U) (x : L) : U →ₗ[ℝ] U :=
  ((e.ad x).toLinearMap.comp U.subtype).codRestrict U (fun _ => hu x (Subtype.property _))

omit [FiniteDimensional ℝ L] in
theorem act_apply (x : L) (y : U) : (act hu x y).val = e.ad x y.val := rfl

theorem act_derives (x : L) : Derives (mJ.restrict C.smooth) (act hu x) := by
  intro y z
  apply Subtype.ext
  rw [act_apply,mJ.restrict_ad,Submodule.coe_add,mJ.restrict_ad,mJ.restrict_ad,act_apply,act_apply]
  exact ExpChart.ad_leibniz C.smooth _ _ _

noncomputable def outer (x : L) := P.symbol (act hu x)

theorem outer_pr (x : L) {i : ℕ} {y : U} (hy : y ∈ series (restrict C mJ) i) :
    outer C mJ hu P x (P.pr i y) = P.pr i (act hu x y) :=
  (act_derives C mJ hu x).symbol_pr P hy

theorem outer_zero {x : L} (hx : x ∈ U) (y : U) : outer C mJ hu P x y = 0 := by
  rw [← P.sum y,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [outer,P.symbol_pr]
  have he : act hu x (P.pr i y) = (mJ.restrict C.smooth).ad ⟨x,hx⟩ (P.pr i y) :=
    Subtype.ext (mJ.restrict_ad C.smooth ⟨x,hx⟩ (P.pr i y)).symm
  rw [he]
  exact P.kill (Nat.lt_succ_self _) ((intrinsic (restrict C mJ)).lower ⟨x,hx⟩ (P.pr_mem i y))

end QINilpotent.PaperI.Scaling
