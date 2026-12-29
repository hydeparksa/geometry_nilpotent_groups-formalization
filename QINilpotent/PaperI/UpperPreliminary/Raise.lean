module

public import QINilpotent.PaperI.UpperInversion.Ordinary
public import QINilpotent.PaperI.ReturnDrift.Theorem

/-! At a higher trial height we can use the same list and the same first coordinate prices. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {P : Plan A τ κ Λ} {r : Dual ℝ U → Axis ι κ Λ → ℝ} {δ q d s : ℝ} (W : Trial P r δ q d)

def Trial.raise (le : d ≤ s) : Trial P r δ q s where
  u := W.u
  v := W.v
  high := W.high
  low := W.low
  hidden := W.hidden
  len := W.len
  floor := W.floor.trans le
  pos := W.pos
  uv := W.uv
  vh := W.vh
  hl := W.hl
  lh := W.lh
  regular := W.regular
  passive := W.passive
  upper := W.upper
  lower := W.lower
  last := W.last
  support i hi := (W.support i hi).raise (by linarith)
  upper_self i := (W.upper_self i).trans_le le
  lower_self i := (W.lower_self i).trans_le le
  pair := W.pair.trans_le le
  rest := W.rest.trans_le le
  ordered := W.ordered.trans_le (by linarith)
  cubic := W.cubic.trans_le le
  shorter j hj := (W.shorter j hj).trans_le le
  time := W.time.imp (fun h => h.trans_le le) fun h => ⟨h.1,h.2.1,h.2.2.trans_le le⟩

noncomputable def Trial.slope := (3+W.v)/2

theorem Trial.space (h : W.v < 1) :
    1+W.v < W.slope ∧ W.slope < 2 := by
  unfold slope
  constructor <;> linarith

end QINilpotent.PaperI.Upper
