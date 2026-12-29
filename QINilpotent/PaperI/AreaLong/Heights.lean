module

public import QINilpotent.PaperI.OrderedHidden.Coordinates
public import QINilpotent.PaperI.AreaCurl.Isolate

/-! A fixed loss of one sixteenth in each visible coordinate suffices. The common intermediate height is still half a degree below the target. -/
@[expose] public section
namespace QINilpotent.PaperI.Exterior.Long
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι)
    {s a b : ℝ}


noncomputable def xcost (s : ℝ) := s/3 + 1/16
noncomputable def pcost (s : ℝ) := s + 1/16
noncomputable def budget (s : ℝ) := 2*s + 1/2
noncomputable def secondCost (s : ℝ) := budget s - xcost s

noncomputable def weight (s : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => xcost s) (fun _ => pcost s)

theorem term (s : ℝ) (i : ι) (j k : ι ⊕ ι)
    (ne : T.T (A.e i) (A.coordinates.e j) (A.coordinates.e k) ≠ 0) :
    weight s j + weight s k = xcost s + pcost s := by
  rcases j with j|j <;> rcases k with k|k
  · exact (ne (A.vanish i j k)).elim
  · rfl
  · exact add_comm _ _
  apply (ne _).elim
  change T.T (A.e i) (A.s j) (A.s k) = 0
  rw [A.row,A.xs,A.xs,zero_mul,zero_mul,sub_zero]

theorem triple (hs : 3 < s) (i j k : ι ⊕ ι)
    (ne : T.T (A.coordinates.e i) (A.coordinates.e j) (A.coordinates.e k) ≠ 0) :
    weight s i + weight s j + weight s k ≤ budget s := by
  rcases i with i|i
  · rw [add_assoc,term A s i j k ne]
    change xcost s + _ ≤ _
    unfold xcost pcost budget
    linarith
  exact (ne (T.mem_first.mp (A.s_mem i) _ _)).elim

theorem marked (s : ℝ) (i : ι) (j k : ι ⊕ ι)
    (ne : T.T (A.coordinates.e j) (A.coordinates.e k) (A.s i) ≠ 0) :
    weight s j + weight s k ≤ xcost s + xcost s := by
  rw [A.last] at ne
  rcases j with j|j
  · rcases k with k|k
    · exact le_rfl
    exact (ne (by change _ * A.x i (A.s k) = 0; rw [A.xs,mul_zero])).elim
  exact (ne (by change A.x i (A.s j) * _ = 0; rw [A.xs,zero_mul])).elim

theorem time_room (hs : 3 < s) : 5/6 < secondCost s / (2*s) := by
  rw [lt_div_iff₀ (by linarith : 0 < 2*s)]
  unfold secondCost budget xcost
  linarith

end QINilpotent.PaperI.Exterior.Long
