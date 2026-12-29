module

public import QINilpotent.PaperI.ExampleCascade.Law

/-! Each displacement has a genuine velocity under the action. The analogous frozen term is the first variation in the unshifted coordinate alone. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

namespace Schedule
variable (P : Schedule)


noncomputable def packet (i : ℕ) (s : Ω) : Plane :=
  P.t i • (P.block i).value (P.t i) (P.whereAt s i)

noncomputable def rate (i : ℕ) (v : V) (s : Ω) : Plane :=
  P.t i • ((P.block i).matrix (P.t i) (P.whereAt s i) (P.J s i 1 v)).1

noncomputable def lead (i : ℕ) (s : Ω) : Plane :=
  P.t i • (P.block i).value 0 (s i)

noncomputable def frozen (i : ℕ) (v : V) (s : Ω) : Plane :=
  P.t i • ((P.block i).matrix 0 (s i) v).1

theorem derivative (i : ℕ) (v : V) (s : Ω) :
    HasDerivAt (fun t : ℝ => P.packet i (P.act (e.exp (t • v)) s)) (P.rate i v s) 0 := by
  have speed : Speed e (fun t : ℝ => e.exp (t • v)) 0 v := by
    simpa only [one_mul] using Speed.line e 1 v 0
  have he := ((P.block i).velocity (P.block i).valid ((P.frame s i).speed speed)
    (P.whereAt s i)).const_smul (P.t i)
  simpa only [packet,rate,P.where_shift,Function.comp_apply,zero_smul,e.zero,P.based,Block.act_one]
    using! he

theorem derivative₀ (i : ℕ) (v : V) (s : Ω) :
    HasDerivAt (fun t : ℝ => P.lead i (P.act (e.exp (t • v)) s)) (P.frozen i v s) 0 := by
  have speed : Speed e (fun t : ℝ => e.exp (t • v)) 0 v := by
    simpa only [one_mul] using Speed.line e 1 v 0
  have he := ((P.block i).velocity zero speed (s i)).const_smul (P.t i)
  simpa only [lead,frozen,P.act_apply,zero_smul,e.zero,Block.act_one] using! he

theorem change (s : Ω) (i : ℕ) :
    (P.block i).response (P.whereAt s i) (P.u s i 1) =
      (P.block i).matrix (P.t i) (P.whereAt s i) := by
  rw [P.based,Block.response,Block.act_one]
  rfl

theorem cont_J (i : ℕ) : Continuous (fun s => P.J s i 1) := by
  induction i with
  | zero => exact continuous_const
  | succ i h =>
    simp only [P.step_J,P.change]
    have hm := ((P.block i).continuous_matrix (P.block i).valid).comp (P.continuous_whereAt i)
    exact h.add ((continuous_const (y := P.t i)).smul (hm.clm_comp h))

theorem cont_packet (i : ℕ) : Continuous (P.packet i) :=
  (continuous_const (y := P.t i)).smul
    (((P.block i).continuous_value (P.block i).valid).comp (P.continuous_whereAt i))

theorem cont_rate (i : ℕ) (v : V) : Continuous (P.rate i v) :=
  (continuous_const (y := P.t i)).smul
    ((((P.block i).continuous_matrix (P.block i).valid).comp
      (P.continuous_whereAt i)).clm_apply ((P.cont_J i).clm_apply continuous_const)).fst

theorem cont_lead (i : ℕ) : Continuous (P.lead i) :=
  (continuous_const (y := P.t i)).smul
    (((P.block i).continuous_value zero).comp (continuous_apply i))

theorem cont_frozen (i : ℕ) (v : V) : Continuous (P.frozen i v) :=
  (continuous_const (y := P.t i)).smul
    ((((P.block i).continuous_matrix zero).comp (continuous_apply i)).clm_apply continuous_const).fst

end Schedule

end QINilpotent.PaperI.Examples.Pulse
