module

public import QINilpotent.PaperI.ThresholdStrips.Section

/-! Translation of the height variable induces a measurable flow. Its orbits are continuous at zero away from the floor. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Roof
variable {A : Type} [MeasurableSpace A] {μ : Measure A} (D : Roof μ)

noncomputable def flow (t : ℝ) (p : D.cell) : D.cell := D.rep (move t p)

theorem flow_rep (t : ℝ) (p : A × ℝ) :
    D.flow t (D.rep p) = D.rep (move t p) := by
  change D.rep (move t ((D.deck^(D.index p)) p)) = _
  rw [D.move_deck,D.rep_deck]

theorem flow_add (s t : ℝ) (p : D.cell) :
    D.flow s (D.flow t p) = D.flow (t+s) p := by
  change D.flow s (D.rep (move t p)) = _
  rw [D.flow_rep,move_add]
  rfl

theorem flow_zero (p : D.cell) : D.flow 0 p = p := by
  rw [flow,move_zero,D.rep_self]

theorem flow_here (t : ℝ) (p : D.cell) (h : p.val.2 + t ∈ Ico 0 (D.r p.val.1)) :
    (D.flow t p).val = (p.val.1,p.val.2+t) :=
  congrArg Subtype.val (D.rep_self (⟨move t p,h⟩ : D.cell))

theorem flow_cont [TopologicalSpace A] (p : D.cell) (hp : 0 < p.val.2) :
    ContinuousAt (fun t => D.flow t p) 0 := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hc : ContinuousAt (fun t : ℝ => (p.val.1,p.val.2+t)) 0 := by fun_prop
  refine hc.congr_of_eventuallyEq ?_
  have h : p.val.2 + 0 ∈ Ioo 0 (D.r p.val.1) :=
    by rw [add_zero]; exact ⟨hp,p.property.2⟩
  have he := (continuousAt_const (y := p.val.2)).add (continuousAt_id (x := (0 : ℝ)))
  filter_upwards [he.eventually (isOpen_Ioo.mem_nhds h)] with t ht
  exact D.flow_here t p ⟨ht.1.le,ht.2⟩

theorem rep_preimage (s : Set D.cell) :
    D.rep ⁻¹' s = ⋃ n : ℤ, (D.deck^n) ⁻¹' (Subtype.val '' s) := by
  ext p
  refine ⟨fun h => mem_iUnion.mpr ⟨D.index p,D.rep p,h,rfl⟩,fun h => ?_⟩
  obtain ⟨n,q,hq,eq⟩ := mem_iUnion.mp h
  have h := D.rep_deck p n
  rw [← eq,D.rep_self] at h
  exact show D.rep p ∈ s from h ▸ hq

variable [IsProbabilityMeasure μ]

theorem rep_measurable : Measurable D.rep := by
  intro s hs
  rw [D.rep_preimage]
  exact MeasurableSet.iUnion fun n => (D.mp_deck n).measurable
    (D.cell_measurable.subtype_image hs)

theorem flow_measurable : Measurable (Function.uncurry D.flow) :=
  D.rep_measurable.comp
    (show Measurable (fun p : ℝ × D.cell => move p.1 p.2.val) by unfold move; fun_prop)

omit [IsProbabilityMeasure μ]

noncomputable def raw : Measure D.cell :=
  (μ.prod volume).comap Subtype.val

theorem raw_apply (s : Set D.cell) : D.raw s = μ.prod volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtypeVal D.cell_measurable).comap_apply _ _

theorem proj : MeasurePreserving Subtype.val D.raw ((μ.prod volume).restrict D.cell) :=
  measurePreserving_subtypeVal D.cell_measurable

end Roof

end Threshold.Strips

end QINilpotent.PaperI
