module

public import QINilpotent.PaperII.PlaneCR.Pairing

/-! Identify integrable densities on an open set using the compactly
supported smooth tests in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L X : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {e : ExpChart G L} {U : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {m n : G → X}

theorem vanish (o : IsOpen U) (l : Integrable m μ)
    (h : ∀ φ : Test e U, (∫ x, φ.val x • m x ∂μ) = 0) :
    ∀ᵐ x ∂μ, x ∈ U → m x = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have p := e.exp.symm.measurableEmbedding
  have a : Integrable (m ∘ e.exp) (μ.map e.exp.symm) := by
    rw [p.integrable_map_iff]
    simpa only [Function.comp_def,e.exp.apply_symm_apply]
  have z := (o.preimage e.exp.continuous).ae_eq_zero_of_integral_contMDiff_smul_eq_zero
    (modelWithCornersSelf ℝ L) (a.integrableOn.locallyIntegrableOn)
    (fun g t k s => by
      rw [p.integral_map]
      simpa only [Function.comp_apply,e.exp.apply_symm_apply] using! h (ofChart g t.contDiff k s))
  simpa only [mem_preimage,Function.comp_apply,e.exp.apply_symm_apply] using p.ae_map_iff.mp z

theorem agree (o : IsOpen U) (l : Integrable m μ) (k : Integrable n μ)
    (h : ∀ φ : Test e U, (∫ x, φ.val x • m x ∂μ) = ∫ x, φ.val x • n x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ U → m x = n x := by
  have t : ∀ φ : Test e U, (∫ x, φ.val x • (m-n) x ∂μ) = 0 := by
    intro φ
    obtain ⟨C,c⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
    have a := (test_cont φ).aestronglyMeasurable (μ := μ)
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (f := fun x => φ.val x • m x) (g := fun x => φ.val x • n x)
      (l.bdd_smul C a (ae_of_all _ c)) (k.bdd_smul C a (ae_of_all _ c)),h φ,sub_self]
  simpa only [Pi.sub_apply,sub_eq_zero] using vanish o (l.sub k) t

end QINilpotent.PaperII.PlaneCR
