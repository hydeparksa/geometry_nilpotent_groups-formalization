module

public import QINilpotent.PaperI.ExampleJets.Steps
public import QINilpotent.PaperI.ExampleJets.Line

/-! The based maps converge. The common Lipschitz bound gives convergence also when the argument varies. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal


namespace Iteration
variable {Ω : Type} (P : Iteration Ω)

theorem exists_map (o : Ω) (g : H) :
    ∃ h : H, Tendsto (fun i => P.u o i g) atTop (𝓝 h) := by
  obtain ⟨a,ha,steps⟩ := (P.regular o).steps 0
  obtain ⟨b,_,hB⟩ := P.bounds 0
  let x := e.exp.symm g
  let C := ‖x‖+2*b*‖x‖^2
  have ht : CauchySeq (fun i => H.coord (P.u o i g)) := by
    refine cauchySeq_of_summable_dist ((ha.mul_left C).of_nonneg_of_le
      (fun i => dist_nonneg) (fun i => ?_))
    have h := (P.frame o (i+1)).estimate (P.frame o i) (P.based o _) (P.based o _)
      (steps i) (hB o _) (hB o _) x
    rw [show e.exp x = g from e.exp.apply_symm_apply g] at h
    rw [dist_comm,dist_eq_norm]
    exact h
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete ht
  exact ⟨H.coord.symm v,(H.chart.symm.continuous.tendsto _).comp hv⟩

noncomputable def map (o : Ω) (g : H) := (P.exists_map o g).choose

theorem point (o : Ω) (g : H) : Tendsto (fun i => P.u o i g) atTop (𝓝 (P.map o g)) :=
  (P.exists_map o g).choose_spec

theorem one (o : Ω) : P.map o 1 = 1 :=
  tendsto_nhds_unique (P.point o _) (by simp [P.based])

theorem joint (o : Ω) {Y : Type*} {l : Filter Y} {z : Y → H} {g} {n : Y → ℕ}
    (hn : Tendsto n l atTop) (hz : Tendsto z l (𝓝 g)) :
    Tendsto (fun p => P.u o (n p) (z p)) l (𝓝 (P.map o g)) := by
  let _ := Paths.metric e Heis.smooth
  have h1 := (P.point o g).comp hn
  have h2 := tendsto_iff_dist_tendsto_zero.mp hz
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (h2.const_mul P.K).add (tendsto_iff_dist_tendsto_zero.mp h1)
  rw [mul_zero,add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun p =>
    (dist_triangle _ (P.u o (n p) g) _).trans
      (add_le_add ((P.bi o (n p)).upper (z p) g) le_rfl)) h

theorem cont (o : Ω) : Continuous (P.map o) := by
  let _ := Paths.metric e Heis.smooth
  refine LipschitzWith.continuous (K := P.K.toNNReal) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.coe_toNNReal _ (zero_le_one.trans (P.bi o 0).unit)]
  exact le_of_tendsto ((P.point o x).dist (P.point o y))
    (Eventually.of_forall fun i => (P.bi o i).upper x y)

end Iteration


end QINilpotent.PaperI.Examples.Heis
