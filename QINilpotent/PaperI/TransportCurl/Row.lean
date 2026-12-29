module

public import QINilpotent.PaperI.TransportForms.Tensor
public import QINilpotent.PaperI.TransportCost.Bilinear

/-! The second reading may be extended arbitrarily. Its failure to intertwine the outer action factors through the first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection LieSubmodule

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    (V : Piece N (second N) U) {q : Dual ℝ H}
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {A : L →ₗ[ℝ] H}
    (h : Reading N q A)

noncomputable def read (q : Dual ℝ H) : U →ₗ[ℝ] Dual ℝ H :=
  ((bracket H).comp V.s).compr₂ q

theorem read_apply (i : U) (x : H) : read V q i x = q ⁅V.s i,x⁆ := rfl

namespace Reading

include h

theorem intertwines (X : L) (i : U) (z : H) (hz : z ∈ second N) :
    read V q i ⁅A X,z⁆ + read V q (V.act A X i) z = 0 := by
  have b := h.invariant X _ (lie_mem_lie (V.mem i) hz)
  rw [leibniz_lie,map_add,add_comm] at b
  rw [read_apply,read_apply,V.act_apply]
  have c := V.descend (q.comp ((bracket H).flip z))
    (fun _ hw => h.kill _ (two_left hw hz)) _ (N.lie_mem (x := A X) (V.mem i))
  exact (congrArg (q ⁅V.s i,⁅A X,z⁆⁆ + ·) c).trans b

theorem visible (i : U) {u v : H} (hu : u ∈ N) (hv : v ∈ N) :
    read V q i ⁅u,v⁆ = (tensor V q).T i (V.p u) (V.p v) := by
  have b := h.project V (V.mem i) hu hv
  rw [V.inv] at b
  exact b.symm

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ H] [Group G] {S : Action G (Hilbert μ)}
    {J : Subgroup G} [J.Normal] {x y z : Values H (Hilbert μ)}

theorem conditional (X : L) (i : U) (hy : Within N y)
    (centre : ∀ l, Q S J (push V.p y l) = 0) :
    Q S J (push (bracket H (A X)) y (read V q i)) =
      -Q S J (y (read V q (V.act A X i))) := by
  let f := (read V q i).comp (bracket H (A X)) + read V q (V.act A X i)
  have he : y f = push V.p y (f.comp V.s) := hy.row
    (fun w hw => (V.descend f (h.intertwines V X i) w hw).symm)
  have b := (congrArg (Q S J) he).trans (centre _)
  dsimp only [f] at b
  rw [map_add,map_add] at b
  exact eq_neg_of_add_eq_zero_left b

theorem mixed (i : U) (hy : Within N y) {v : H} (hv : v ∈ N) :
    push (bracket H v) y (read V q i) = push V.p y ((tensor V q).T i (V.p v)) :=
  hy.row (f := (read V q i).comp (bracket H v))
    (g := ((tensor V q).T i (V.p v)).comp V.p) (fun _ hw => h.visible V i hv hw)

theorem quadratic [FiniteDimensional ℝ U] (i : U) (hx : Within N x) (hy : Within N y)
    (ax : Well (push V.p x)) (ay : Well (push V.p y))
    (hz : Realises z (fun ω => ⁅rep x ω,rep y ω⁆)) :
    z (read V q i) = bi ((tensor V q).T i) (push V.p x) (push V.p y) := by
  apply Lp.ext
  filter_upwards [hx,hy,hz (read V q i),bi_real ((tensor V q).T i) ax ay
    ((rep_real x).push V.p) ((rep_real y).push V.p)] with ω a b c d
  rw [c,d]
  exact h.visible V i a b

end Reading

end QINilpotent.PaperI.Transport
