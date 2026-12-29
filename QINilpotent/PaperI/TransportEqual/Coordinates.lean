module

public import QINilpotent.PaperI.TransportPairs.Reduced
public import QINilpotent.PaperI.LoopSecond.List

/-! Use two copies of a basis to separate the regular and measured coordinates. The second copy takes values in the radical, so two expensive entries never occur in a nonzero pair. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}

open Loops
variable {κ : Type*} [Fintype κ] (b : Basis κ ℝ U)

noncomputable def splitCoordinates (T : Triple U ℝ) (b : Basis κ ℝ U) :
    Coordinates T (κ ⊕ κ) where
  e := Sum.elim b (inward (radical T) ∘ b)
  r := Sum.elim (fun i => (b.coord i).comp (outside (radical T)))
    (fun i => (b.coord i).comp (outside T.common))
  rest x := by
    have hc : x - outside T.common x ∈ radical T :=
      first_le_radical T (T.common_le_first (inside T.common x))
    have hr : outside (radical T) (outside T.common x) = outside (radical T) x := by
      have hh := outside_kill hc
      rw [map_sub,sub_eq_zero] at hh
      exact hh.symm
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply,Function.comp_apply,
      Basis.coord_apply,b.sum_repr,← map_smul,← _root_.map_sum]
    change x - (outside (radical T) x +
      (outside T.common x - outside (radical T) (outside T.common x))) ∈ _
    rw [hr,add_sub_cancel]
    exact inside T.common x

def pairHeight (κ : Type*) (u v : ℝ) : κ ⊕ κ → ℝ :=
  Sum.elim (fun _ => u) (fun _ => v)

theorem split_regular (T : Triple U ℝ) (j : κ) :
    (splitCoordinates T b).r (.inl j) ∈ (radical T).dualAnnihilator :=
  off_regular le_rfl _

theorem split_measured (T : Triple U ℝ) (j : κ) :
    (splitCoordinates T b).r (.inr j) ∈ T.common.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun x hx => by
    change b.coord j (outside T.common x) = 0
    rw [outside_kill hx,map_zero]

theorem split_below {u v d : ℝ} (red : Reduced T) (le : u ≤ v) (lt : u+v < d)
    (x : U) (j k : κ ⊕ κ)
    (nz : T.T x ((splitCoordinates T b).e j) ((splitCoordinates T b).e k) ≠ 0) :
    pairHeight κ u v j + pairHeight κ u v k < d := by
  rcases j with j|j <;> rcases k with k|k
  · exact (add_le_add le_rfl le).trans_lt lt
  · exact lt
  · exact (add_comm _ _).trans_lt lt
  · exact (nz (red.lrr x (inward_mem _ _) (inward_mem _ _))).elim

end QINilpotent.PaperI.Transport
