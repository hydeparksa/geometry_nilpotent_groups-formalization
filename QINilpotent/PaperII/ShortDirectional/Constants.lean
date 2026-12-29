module

public import QINilpotent.PaperII.ShortDirectional.Derivative

/-! The signed power sums of each of the readings are independent of the target point. This is the volume growth case of the finite type argument. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s : Set G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : G → E} {S : Type*} (l : S → (E →L[ℝ] ℝ)) (n : ℕ)
    (h : AreaMap H μ F s) (a : LocallyLipschitz g)
variable [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {v : S → V}

include h a in
theorem constants (w : Law H μ F s) (k : LipschitzWith K F)
    (b : ∀ x, ‖g x‖ ≤ C) (y : AnalyticOnNhd ℝ v univ)
    (d : Submodule.span ℝ (range v) = ⊤) (p : Continuous l)
    (t : ∀ z, ∀ᵐ x ∂μ, x ∈ s → l z (diff e i g x (H.cofactorField F (v z) x)) = 0)
    (z : S) :
    ∃ c : ℂ, fibreSum e D F s (fun x => (l z (g x) : ℂ)^n) =ᵐ[μ] fun _ => c := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  obtain ⟨m,r⟩ := polynomial H (μ.map e.exp.symm) y d (continuous_point l n p)
    (spans l n) (moment l n h a) (fun u => derivative l n h a u _ w (t u))
  obtain ⟨P,q,r⟩ := r (point l n z)
  have f := (smooth l n (point l n z)).continuous.comp a.continuous
  have u := h.local_weight f.aestronglyMeasurable (integrable_weight l n h a _)
  exact ⟨P 0,BallGrowth.constant H (h.moment_growth k f (power_cost l n b z)) u
    (moment_apply l n h a _) q r⟩

end QINilpotent.PaperII.ShortDirectional
