module

public import QINilpotent.PaperI.CubicRelation.Symbols

/-! Changing representatives separately at every radius preserves every ray limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {f g : ℝ → Ω → Z} {x : Z}

theorem samples_event {P : ℕ → Ω → Prop} (h : ∀ n, ∀ᵐ ω ∂μ, P n ω) :
    ∀ᶠ z in samples μ, P z.1 z.2 := by
  change Tendsto (fun n => μ {ω | ¬ P n ω}) atTop (𝓝 0)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ae_iff.mp (h n)).symm)

theorem RayReading.congr {j : ℕ} (h : RayReading μ j f x) (eq : ∀ t, f t =ᵐ[μ] g t) :
    RayReading μ j g x := by
  apply Tendsto.congr' _ h
  filter_upwards [samples_event (P := fun n ω =>
    f (radius n ^ j) ω = g (radius n ^ j) ω) (fun _ => eq _)] with z hz
  exact congrArg (dy z.1 ^ j • ·) hz

end QINilpotent.PaperI.Geometry
