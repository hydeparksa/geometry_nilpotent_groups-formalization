module

public import QINilpotent.PaperI.ExampleEngel.Hull

/-! The two fixed maps carry a nonergodic invariant probability supported on a single orbit closure. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Geometry MeasureTheory Measure
open scoped ENNReal

instance hausdorff : T2Space G := e.exp.t2Space

instance mapMeas : MeasurableSpace (G → G) := borel (G → G)
instance mapBorel : BorelSpace (G → G) := ⟨rfl⟩

noncomputable def law : Measure (G → G) :=
  ENNReal.ofReal (3/4) • dirac ⇑(point false) + ENNReal.ofReal (1/4) • dirac ⇑(point true)

theorem probability : IsProbabilityMeasure law := by
  constructor
  simp only [law,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem support : ∀ᵐ f ∂law, ∃ b, f = ⇑(point b) := by
  refine ae_add_measure_iff.mpr ⟨ae_smul_measure ?_ _,ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq,eventually_pure]
    exact ⟨false,rfl⟩
  rw [ae_dirac_eq,eventually_pure]
  exact ⟨true,rfl⟩

theorem on_hull : ∀ᵐ f ∂law, f ∈ closure (range (rebased (F Real.pi))) := by
  filter_upwards [support] with f hf
  obtain ⟨b,rfl⟩ := hf
  exact member b

theorem invariant (x : G) : MeasurePreserving (fun f => rebased f x) law law := by
  have hc : Continuous (fun f : G → G => rebased f x) :=
    continuous_pi fun _ => (continuous_apply _).inv.mul (continuous_apply _)
  have hm := hc.measurable
  refine ⟨hm,?_⟩
  rw [law,Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable,Measure.map_dirac,Measure.map_dirac,fixed,fixed]

theorem nonergodic :
    ∃ B : Set (G → G), MeasurableSet B ∧ 0 < law B ∧ law B < 1 ∧
      ∀ x : G, ∀ᵐ f ∂law, rebased f x ∈ B ↔ f ∈ B := by
  have ne : ⇑(point true) ≠ ⇑(point false) := by
    intro h
    have hh := congrArg (fun f : G → G => (f (exp A)).v.1) h
    norm_num [point,sign,exp,A] at hh
  have mass : law {⇑(point false)} = ENNReal.ofReal (3/4) := by
    simp [law,dirac_apply',ne]
  refine ⟨{⇑(point false)},measurableSet_singleton _,by rw [mass]; positivity,
    by rw [mass,ENNReal.ofReal_lt_one]; norm_num,?_⟩
  intro x
  filter_upwards [support] with f hf
  obtain ⟨b,rfl⟩ := hf
  rw [fixed]

end QINilpotent.PaperI.Examples.Engel
