module

public import QINilpotent.PaperI.ThresholdStrips.Motion
public import QINilpotent.PaperI.ThresholdStrips.Marginal

/-! Combine the vertical suspension with the compact group of phases. The resulting Heisenberg action factors through the horizontal plane. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Stack
variable {R : ℕ → ℝ} (P : Stack R)

noncomputable abbrev Ω := Phase.G R × P.B

noncomputable def measure : Measure P.Ω := (Phase.law R).prod P.law

instance prob : IsProbabilityMeasure P.measure := by unfold measure; infer_instance

noncomputable def shift (g : H) (p : P.Ω) : P.Ω :=
  (p.1 + Phase.line R g.x,P.D.flow g.y p.2)

theorem mp (g : H) : MeasurePreserving (P.shift g) P.measure P.measure :=
  (Phase.translate R g.x).prod (P.flow_mp g.y)

theorem one (p : P.Ω) : P.shift 1 p = p := by simp [shift,Roof.flow_zero]

theorem mul (g h : H) (p : P.Ω) : P.shift (g*h) p = P.shift h (P.shift g p) := by
  simp [shift,Roof.flow_add,add_assoc]

theorem plane (g h : H) (hx : g.x = h.x) (hy : g.y = h.y) : P.shift g = P.shift h := by
  ext1 p
  rw [shift,shift,hx,hy]

noncomputable def reflect (p : P.Ω) : P.Ω := (-p.1,p.2)

theorem preserve : MeasurePreserving P.reflect P.measure P.measure :=
  (Phase.reflect R).prod (MeasurePreserving.id P.law)

theorem invol : Function.Involutive P.reflect := fun p => by simp [reflect]

theorem reverse (g : H) (p : P.Ω) :
    P.reflect (P.shift g p) = P.shift ⟨-g.x,g.y,0⟩ (P.reflect p) := by
  simp [reflect,shift,add_comm]

theorem cont :
    ∀ᵐ p ∂P.measure, ContinuousAt (fun g : H => P.shift g p) 1 := by
  have hh : ∀ᵐ p ∂P.measure, ContinuousAt (fun t => P.D.flow t p.2) 0 :=
    (measurePreserving_snd (μ := Phase.law R)).quasiMeasurePreserving.ae P.flow_cont
  filter_upwards [hh] with p hp
  change ContinuousAt (fun t => P.D.flow t p.2) (H.y 1) at hp
  have hc : ContinuousAt (fun g : H => p.1 + Phase.line R g.x) 1 :=
    (continuous_const.add ((Phase.cont R).comp H.continuous_x)).continuousAt
  exact hc.prodMk (hp.comp H.continuous_y.continuousAt)

noncomputable def k (p : P.Ω) := P.kind p.2
noncomputable def y (p : P.Ω) := P.height p.2
noncomputable def x (p : P.Ω) := Phase.read R (P.k p) p.1

theorem k_measurable : Measurable P.k := P.kind_measurable.comp measurable_snd
theorem y_measurable : Measurable P.y := P.height_measurable.comp measurable_snd

theorem x_measurable : Measurable P.x :=
  (measurable_from_prod_countable_right
    (f := fun z : ℕ × Phase.G R => Phase.read R z.1 z.2)
    (Phase.measurable_read R)).comp (P.k_measurable.prodMk measurable_fst)

theorem within (p : P.Ω) (g : H) (h : P.y p + g.y ∈ Ico 0 (R (P.k p))) :
    P.k (P.shift g p) = P.k p ∧ P.y (P.shift g p) = P.y p + g.y ∧
      ∃ n : ℤ, P.x (P.shift g p) = P.x p + g.x / R (P.k p) + n * (2 * Real.pi) := by
  obtain ⟨hk,hy⟩ := P.same p.2 g.y h
  have he : P.k (P.shift g p) = P.k p := hk
  refine ⟨he,hy,?_⟩
  rw [x,he]
  exact Phase.travel R _ _ _

end Stack

end Threshold.Strips

end QINilpotent.PaperI
