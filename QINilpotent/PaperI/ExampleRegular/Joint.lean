module

public import QINilpotent.PaperI.ExampleStrips.Theorem
public import QINilpotent.PaperI.ExampleThreshold.Metric

/-! Joint measurability for the concrete ergodic actions used in the two examples. The smooth sample cocycles are jointly measurable by Family.joint. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

theorem product_measurable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Add A] [MeasurableAdd₂ A] {p : ℝ → A} {q : ℝ → B → B}
    (hp : Measurable p) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (fun g : H => fun z : A × B =>
      (z.1 + p g.x,q g.y z.2))) :=
  (measurable_snd.fst.add (hp.comp (H.continuous_x.measurable.comp measurable_fst))).prodMk
    (hq.comp ((H.continuous_y.measurable.comp measurable_fst).prodMk measurable_snd.snd))

open scoped Threshold.Strips in
theorem stack_measurable {R : ℕ → ℝ} (L : Threshold.Strips.Stack R) :
    Measurable (Function.uncurry L.shift) :=
  product_measurable (Threshold.Strips.Phase.cont R).measurable L.D.flow_measurable

theorem joint_sample {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/6) :
    ∃ U : Sample a, Measurable (Function.uncurry U.P.T.shift) := by
  obtain ⟨C,h⟩ := bounds
  obtain ⟨L⟩ := Threshold.Strips.stack ge summable
  have hk := cost_pos h
  let ε := min Waves.strip.time (Waves.energyA / 2 / cost C)
  have he : 0 < ε := lt_min Waves.strip.time_pos (by have := Waves.energy_pos; positivity)
  let t (i : ℕ) := ε * R i ^ (-a)
  have hp (i) : 0 ≤ t i := mul_nonneg he.le (Real.rpow_nonneg (pos _).le _)
  have hb (i) : t i ≤ Waves.strip.time :=
    (mul_le_of_le_one_right he.le (Real.rpow_le_one_of_one_le_of_nonpos (ge i) (neg_nonpos.mpr ha))).trans
      (min_le_left _ _)
  let P : Pattern := ⟨L.sample,t,hp,hb⟩
  have T : P.Times ε a := ⟨he,ha,ha',fun _ => rfl⟩
  obtain ⟨z,hz,_⟩ := P.primitives P.L.common
  refine ⟨⟨P,ε,T,z,hz,cost C,hk,by rw [mul_comm]; exact (le_div_iff₀ hk).mp (min_le_right _ _),
    fun _ hj => T.estimate h hj (hz _)⟩,?_⟩
  exact stack_measurable L

end QINilpotent.PaperI.Examples.Strips
namespace QINilpotent.PaperI.Examples.Pulse

theorem Law.joint_action {P : Schedule} (L : Law P) :
    Measurable (Function.uncurry L.T.shift) := by
  rw [L.shift]
  exact P.twist.motion.cont.measurable

end QINilpotent.PaperI.Examples.Pulse
