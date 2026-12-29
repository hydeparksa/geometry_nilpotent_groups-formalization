module

public import QINilpotent.PaperII.Moments.Branch

/-! Paper II, red:moment. There is one polynomial pair per pair
of chart domains with a positive set of controlled fibres. Empty
parameter spaces are included in the argument. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open Projected

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}

theorem red_moment (h : Equation H μ F s X R g u) (j : Function.Injective X)
    (n : NoRankOne X) :
    ∃ B : Set (Branch H X R), B.Countable ∧
      ∀ᵐ x ∂μ, x ∈ s → ∃ b ∈ B, g x = b.P (F x) ∧ u x = b.Q (F x) := by
  let T := pairs e F
  have : Countable T := (pairs_countable e F).to_subtype
  let S := {t : T | Positive μ F s t.val.1 t.val.2}
  choose b a using fun t : S => h.branch j n t.val.property.2 t.property
  refine ⟨range b,countable_range _,?_⟩
  have good (t : T) : ∀ᵐ x ∂μ, x ∈ s → Fits F t.val.1 t.val.2 x → t ∈ S := by
    by_cases q : t ∈ S
    · exact ae_of_all _ fun _ _ _ => q
    have z : ∀ᵐ x ∂μ, ¬ (x ∈ s ∧ Fits F t.val.1 t.val.2 x) := of_not_not q
    exact z.mono fun _ k m f => (k ⟨m,f⟩).elim
  filter_upwards [H.ae_pansu μ h.law.lip,h.nonsingular,ae_all_iff.mpr good,
    ae_all_iff.mpr a] with x p z v r
  intro m
  obtain ⟨t,f⟩ := Fibres.cover e h.law.lip.continuous (red_center h.law.lip p z)
  let y : S := ⟨t,v t m f⟩
  exact ⟨b y,mem_range_self y,r y m f⟩

end QINilpotent.PaperII.Moments
