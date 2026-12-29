module

public import QINilpotent.PaperI.PowerSymbol.Common
public import QINilpotent.PaperI.AreaRows.Actual
public import QINilpotent.PaperI.HessianGrowth.Triple

/-! Finite coordinate systems reconstruct the measured space modulo the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]

structure Coordinates (T : Triple U ℝ) (ι : Type*) [Fintype ι] where
  e : ι → U
  r : ι → Dual ℝ U
  rest : ∀ x, x - ∑ i, r i x • e i ∈ T.common

namespace Coordinates

noncomputable def basis (T : Triple U ℝ) (b : Basis ι ℝ U) : Coordinates T ι where
  e := b
  r := b.coord
  rest x := by simp only [Basis.coord_apply,b.sum_repr,sub_self,Submodule.zero_mem]

noncomputable def frame (b : Flag.Frame T ι) : Coordinates T ι where
  e := b.e
  r := Powers.reading b
  rest x := by
    simp only [Powers.reading,LinearMap.comp_apply,Basis.coord_apply,b.e.sum_repr]
    change x - (x - dismissed b x) ∈ T.common
    rw [sub_sub_cancel]
    exact dismissed_mem b x

variable (b : Coordinates T ι)

theorem expand (l : Dual ℝ U) (hl : ∀ x ∈ T.common, l x = 0) (x : U) :
    l x = ∑ i, b.r i x * l (b.e i) := by
  have he := hl _ (b.rest x)
  rw [map_sub,_root_.map_sum] at he
  simpa only [map_smul,smul_eq_mul] using sub_eq_zero.mp he

theorem first (x y z : U) : T.T x y z = ∑ i, b.r i x * T.T (b.e i) y z :=
  b.expand ((T.T.flip y).flip z) (fun _ hx => T.mem_first.mp (T.common_le_first hx) _ _) x

theorem middle (x y z : U) : T.T x y z = ∑ i, b.r i y * T.T x (b.e i) z :=
  b.expand ((T.T x).flip z) (fun _ hy => T.middle_zero hy _ _) y

theorem last (x y z : U) : T.T x y z = ∑ i, b.r i z * T.T x y (b.e i) :=
  b.expand (T.T x y) (fun _ hz => T.mem_common.mp hz _ _) z

end Coordinates

end QINilpotent.PaperI.Loops
