module

public import QINilpotent.PaperII.Fibres.Restriction

/-! A compactly supported Borel weight in the target can be used
in a distributional identity once a smooth plateau has been inserted. -/
@[expose] public section
namespace QINilpotent.PaperII.Counts
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} {r p b : G → ℝ} {a M : ℝ}
variable {A : Type*} [MeasurableSpace A] {ζ : Measure A} {d : A → ℝ} {f : A → G}

theorem weight (h : Vanishes e ζ f d W) (m : Measurable f)
    (t : ∀ φ : Test e W, Integrable (fun x => φ.val (f x) * d x) ζ)
    (o : IsOpen W) (cp : IsCompact K) (k : K ⊆ W)
    (me : Measurable b) (bd : ∀ y, ‖b y‖ ≤ M) (z : ∀ y ∉ K, b y = 0) :
    Integrable (fun x => b (f x) * d x) ζ ∧ (∫ x, b (f x) * d x ∂ζ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  obtain ⟨φ,hφ⟩ := plateau e o cp k
  have a : Annihilates ζ (e.exp.symm ∘ f) (fun x => φ.val (f x) * d x) := by
    intro p hp
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h (timesTest hp φ))
    have q := timesTest_value hp φ (e.exp.symm (f x))
    simp only [value,e.exp.apply_symm_apply] at q
    rw [q,mul_assoc]
    rfl
  have w := a.bounded (e.exp.symm.measurable.comp m) (t φ)
    (me.comp e.exp.measurable) (fun y => bd (e.exp y))
  simp only [Function.comp_apply,e.exp.apply_symm_apply] at w
  have u : (fun x => b (f x) * d x) = fun x => b (f x) * (φ.val (f x) * d x) := by
    funext x
    by_cases v : f x ∈ K
    · simp [hφ _ v]
    simp [z _ v]
  rw [u]
  exact ⟨(t φ).bdd_mul (me.comp m).aestronglyMeasurable (ae_of_all _ fun x => bd (f x)),w⟩

end QINilpotent.PaperII.Counts
