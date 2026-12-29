module

public import QINilpotent.PaperII.LineArea.Length

/-! A unit slab of basepoints counts every line with the required
normalisation. This replaces a choice of quotient Haar measure. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing.Sheet
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S : Set G}
    {v : V} {x y : G} {r s t : ℝ} {k l C : ℝ≥0}
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [SFinite μ] [IsMulRightInvariant μ]
    {τ : G → ℝ} {a : G → ENNReal}

def slab (τ : G → ℝ) : Set G := τ ⁻¹' Icc 0 1

omit [SFinite μ] [IsMulRightInvariant μ] [SecondCountableTopology G]
    [IsTopologicalGroup G] in
theorem measurable_slab (c : Coordinate P v τ) : MeasurableSet (slab τ) :=
  measurableSet_Icc.preimage c.cont.measurable

omit [SecondCountableTopology G] in
theorem shift (μ : Measure G) [IsMulRightInvariant μ] (c : Coordinate P v τ) (m : Measurable a)
    (s : ℝ) : (∫⁻ x in slab τ, a (path P x v s) ∂μ) =
      ∫⁻ x, (Icc (τ x-1) (τ x)).indicator (fun _ => a x) s ∂μ := by
  let g (x : G) := (Icc (τ x-1) (τ x)).indicator (fun _ => a x) s
  have b : Measurable g := m.indicator
    ((measurableSet_le (c.cont.measurable.sub_const 1) measurable_const).inter
      (measurableSet_le measurable_const c.cont.measurable))
  rw [← lintegral_indicator (measurable_slab c)]
  refine Eq.trans ?_ ((measurePreserving_mul_right μ (P.lift (s • v))).lintegral_comp b)
  apply lintegral_congr
  intro x
  have k : x ∈ slab τ ↔ s ∈ Icc (τ (path P x v s)-1) (τ (path P x v s)) := by
    simp only [slab,mem_preimage,mem_Icc,c.along]
    constructor <;> rintro ⟨u,h⟩ <;> constructor <;> linarith
  by_cases t : x ∈ slab τ
  · exact (indicator_of_mem t _).trans (indicator_of_mem (k.mp t) (fun _ => a (path P x v s))).symm
  · exact (indicator_of_notMem t _).trans (indicator_of_notMem (mt k.mpr t) (fun _ => a (path P x v s))).symm

omit [SecondCountableTopology G] in
theorem average (μ : Measure G) [SFinite μ] [IsMulRightInvariant μ]
    (c : Coordinate P v τ) (m : Measurable a) :
    (∫⁻ x in slab τ, ∫⁻ s : ℝ, a (path P x v s) ∂volume ∂μ) =
      ∫⁻ x, a x ∂μ := by
  have p : Continuous (fun z : G × ℝ => path P z.1 v z.2) := by
    simp only [path,Horizontal.lift,map_smul]
    exact continuous_fst.mul (e.exp.continuous.comp (continuous_snd.smul continuous_const))
  rw [lintegral_lintegral_swap (f := fun x s => a (path P x v s)) (m.comp p.measurable).aemeasurable]
  simp_rw [shift μ c m]
  have q : Measurable (fun z : ℝ × G => (Icc (τ z.2-1) (τ z.2)).indicator (fun _ => a z.2) z.1) :=
    (m.comp measurable_snd).indicator
      ((measurableSet_le ((c.cont.measurable.comp measurable_snd).sub_const 1)
        measurable_fst).inter (measurableSet_le measurable_fst (c.cont.measurable.comp measurable_snd)))
  rw [lintegral_lintegral_swap
    (f := fun s x => (Icc (τ x-1) (τ x)).indicator (fun _ => a x) s) q.aemeasurable]
  simp only [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,sub_sub_cancel,
    ENNReal.ofReal_one,mul_one]

end QINilpotent.PaperII.Crossing.Sheet
