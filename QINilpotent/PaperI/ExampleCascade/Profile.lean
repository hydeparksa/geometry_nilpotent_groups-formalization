module

public import QINilpotent.PaperI.ExampleCascade.Velocities

/-! The velocity series telescopes through the successive frames. This verifies the first marking and the cut primitive formula on the limit family. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

theorem planeField {f : Ω → Plane} (hc : Continuous f) : PlaneField f := by
  obtain ⟨K,h⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable,K,fun s => h s (mem_univ _)⟩

namespace Schedule
variable (P : Schedule)


theorem telescope (n : ℕ) (s : Ω) (v : V) :
    ∑ i ∈ Finset.range n, P.rate i v s = (P.J s n 1 v).1-v.1 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,J,ContinuousLinearMap.id_apply,sub_self]
  | succ n h =>
    rw [Finset.sum_range_succ,h,P.step_J,P.change]
    change _ = (P.J s n 1 v).1 + P.rate n v s - v.1
    abel

theorem uniform_J : ∃ K : ℝ, 1 ≤ K ∧ ∀ s i, ‖P.J s i 1‖ ≤ K := by
  obtain ⟨K,hK,b⟩ := P.seq.bounds 0
  exact ⟨K,hK,fun s i => b s i 1⟩

end Schedule

namespace Law
variable {P : Schedule} (L : Law P)


noncomputable def profile : Profile L.family where
  d := P.packet
  p := P.rate
  value i := planeField (P.cont_packet i)
  slope i v := planeField (P.cont_rate i v)
  diff i v s := by rw [L.shift]; exact P.derivative i v s
  limit v s := by
    simp only [P.telescope]
    have hc : Continuous (fun w : FrameMap => (w v).1-v.1) := by fun_prop
    exact (hc.tendsto _).comp ((P.seq.tends s).tendsto_at 1)
  bound v := by
    obtain ⟨K,_,b⟩ := P.uniform_J
    refine ⟨K * ‖v‖ + ‖v.1‖,fun n s => ?_⟩
    rw [P.telescope]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_fst_le _).trans ((P.J s n 1).le_of_opNorm_le (b s n) v)) le_rfl)

theorem identity : L.family.Identity := L.profile.expansion.identity

theorem marked : L.family.F.Marked e L.T.S L.family.θ := L.profile.expansion.marked

end Law

end QINilpotent.PaperI.Examples.Pulse
