module

public import QINilpotent.PaperI.ReturnFixed.Differences
public import QINilpotent.Common.OpenChart

/-! A finite basis of horizontal flows suffices for joint invariance and for a primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

omit [IsTopologicalGroup G] [MetricSpace G] in
theorem cocycle_one (add : ∀ g h, f (g*h) = f g + S.T g (f h)) : f 1 = 0 := by
  have b := add 1 1
  rwa [one_mul,S.one,left_eq_add] at b

variable [FiniteDimensional ℝ L] [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)

include H

theorem generate (T : Subgroup G) (h : ∀ j, ∀ t : ℝ, e.exp (t • i (v j)) ∈ T) :
    T = ⊤ := by
  let N := e.directions T
  have a (j : ι) : i (v j) ∈ N := ExpChart.mem_directions _ _ (h j)
  have first (u : V) : i u ∈ N := by
    rw [← v.sum_repr u,_root_.map_sum]
    exact N.sum_mem fun j _ => by rw [map_smul]; exact N.smul_mem _ (a j)
  exact ExpChart.top_of_directions H.smooth
    (H.eq_top first (fun t _ hy => ExpChart.ad_directions H.smooth (first t) hy))

theorem primitive_of_lines (add : ∀ g h, f (g*h) = f g + S.T g (f h))
    (p : ∀ j, ∀ t : ℝ, f (e.exp (t • i (v j))) = S.T (e.exp (t • i (v j))) x - x) :
    ∀ g, f g = S.T g x - x := by
  let T : Subgroup G := {
    carrier := {g | f g = S.T g x - x}
    one_mem' := by simp only [mem_ofPred_eq,cocycle_one add,S.one,sub_self]
    mul_mem' := by
      intro g h hg hh
      change f g = _ at hg
      change f h = _ at hh
      change f (g*h) = _
      rw [add,hg,hh,map_sub,S.mul]
      abel
    inv_mem' := by
      intro g hg
      change f g = _ at hg
      change f g⁻¹ = _
      have b := add g⁻¹ g
      rw [inv_mul_cancel,cocycle_one add,hg,map_sub,← S.mul,inv_mul_cancel,S.one] at b
      rw [← add_sub_assoc] at b
      exact eq_sub_of_add_eq (sub_eq_zero.mp b.symm) }
  exact (T.eq_top_iff').mp (generate H v T p)

theorem joint (p : ∀ j, ∀ t : ℝ, S.T (e.exp (t • i (v j))) x = x) :
    ∀ g, S.T g x = x := by
  intro g
  apply sub_eq_zero.mp
  exact (primitive_of_lines H v (f := fun _ => 0) (S := S) (x := x)
    (fun _ _ => by simp) (fun j t => by simp [p]) g).symm

end QINilpotent.PaperI.Returns
