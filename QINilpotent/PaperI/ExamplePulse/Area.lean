module

public import QINilpotent.PaperI.ExamplePulse.Linear
public import QINilpotent.PaperI.ExamplePulse.Rate

/-! Integration by parts computes the signed area of one central harmonic on any invariant joining. Its coefficient is strictly negative. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

noncomputable def moment := ∫ y in Ico (0:ℝ) 1, y * A y^2

theorem moment_pos : 0 < moment := by
  refine Waves.positive (continuous_id.mul (smoothA.continuous.pow 2))
    (fun x hx => mul_nonneg hx.1 (sq_nonneg _)) (x := 1/2) (by norm_num) ?_
  norm_num [Waves.centre]

theorem density_mean : (∫ y in Ico (0:ℝ) 1, density y) = -moment := by
  let f (y : ℝ) := y^2 * A y^2 / 2
  have hd (y : ℝ) : HasDerivAt f (y * A y^2 + density y) y := by
    convert (((hasDerivAt_id' y).pow 2).mul
      (((smoothA.differentiable (by simp) y).hasDerivAt).pow 2)).div_const 2 using 1
    unfold density
    simp only [Pi.pow_apply]
    ring
  have h : Continuous (fun y => y * A y^2) := continuous_id.mul (smoothA.continuous.pow 2)
  have hc : Continuous density := by unfold density; fun_prop
  have he := Waves.ftc zero_le_one hd (h.add hc)
  rw [integral_add (Waves.on_unit h) (Waves.on_unit hc)] at he
  simp [f,(Waves.flat (s := 1) (by norm_num [middle])).1] at he
  unfold moment
  linarith

noncomputable def coefficient := -(2 * π^2 * moment)

theorem negative : coefficient < 0 := neg_neg_of_pos (by have := moment_pos; positivity)

theorem wedge_mean {μ : Measure Lattice.Ω} [IsProbabilityMeasure μ] {i : ℕ}
    (h : Lattice.Uniform μ i) (z : ℝ) (v : V) (hv : v.2 = 0) :
    (∫ s, wedge z v (angle (s i)) ∂μ) = 2 * coefficient * v.1.1 := by
  have hc : Continuous (fun s => wedge z v (angle s)) := by
    have a := (evaluation (D.packet.slice zero)).1
    have b := coordinates (z := z) zero v
    exact (a.fst.mul b.snd).sub (a.snd.mul b.fst)
  have he := Lattice.two_average h hc (e.exp ((1/4:ℝ) • Z))
    (fun y => 4 * π^2 * v.1.1 * density y) (by
      intro g
      simp only [wedge,(evaluation (D.packet.slice zero)).2,
        (evaluation ((D.response_packet z).slice zero)).2,shift_z,
        show 2*π*(1/4) = π/2 by ring]
      exact averaged z v hv (phase g))
  rw [he,integral_const_mul,density_mean,coefficient]
  ring

end QINilpotent.PaperI.Examples.Pulse
