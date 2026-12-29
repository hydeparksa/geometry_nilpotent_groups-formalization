module

public import QINilpotent.PaperI.OrdinaryLayers.Layers

/-! Any splitting gives the two ordinary projections and their skew bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)
namespace Split
variable [FiniteDimensional ℝ L]

noncomputable def twoBracket : P.Layer 0 →ₗ[ℝ] P.Layer 0 →ₗ[ℝ] P.Layer 1 :=
  LinearMap.mk₂ ℝ (fun x y => P.project 1 (e.ad x.val y.val))
    (by intros; simp only [Submodule.coe_add,map_add,add_apply])
    (by intros; simp only [Submodule.coe_smul_of_tower,map_smul,smul_apply])
    (by intros; simp only [Submodule.coe_add,map_add])
    (by intros; simp only [Submodule.coe_smul_of_tower,map_smul])

omit [FiniteDimensional ℝ L] in
theorem twoBracket_apply (x y : P.Layer 0) : P.twoBracket x y = P.project 1 (e.ad x.val y.val) :=
  rfl

theorem twoBracket_project (x y : L) :
    P.project 1 (e.ad x y) = P.twoBracket (P.project 0 x) (P.project 0 y) := by
  apply Subtype.ext
  rw [P.twoBracket_apply,P.project_val,P.project_val,P.project_val,P.project_val]
  exact (P.ad_symbol (i := 0) (j := 0) (x := x) (y := y) Submodule.mem_top
    Submodule.mem_top).symm.trans (P.ad_piece x y 0 0)

noncomputable def ordinary : Ordinary e (P.Layer 0) (P.Layer 1) where
  smooth := C.smooth
  p := P.project 0
  q := P.project 1
  γ := P.twoBracket
  skew x y := by
    rw [twoBracket_apply,twoBracket_apply,ExpChart.ad_skew C.smooth x.val y.val,map_neg]
  kill x y := (P.first_ker _).mpr ((intrinsic C).lower x (p := 0) Submodule.mem_top)
  br := P.twoBracket_project

end Split

end QINilpotent.PaperI.Scaling
