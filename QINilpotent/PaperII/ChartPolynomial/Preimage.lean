module

public import QINilpotent.PaperII.ChartPolynomial.Frame

/-! The exceptional sets for polynomial identities can be removed
simultaneously for countably many branches. Values in a vector space
are separated by its algebraic dual. -/
@[expose] public section
namespace QINilpotent.PaperII.ChartPolynomial
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [FiniteDimensional ℝ V]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {x : G} {v : V} {p q : G → E} {r : G → ℝ} {a : G → Z}
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {b : G → Z}

def Nonsingular (e : ExpChart G L) (D : Dilations G) (μ : Measure G) (F : G → G) : Prop :=
  ∀ᵐ x ∂μ, signed e D F x ≠ 0

theorem Nonsingular.pull (H : Stratified e D i c) (h : Nonsingular e D μ F)
    (hf : LocallyLipschitz F) {P : G → Prop} (hp : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, P (F x) := by
  let S := {y | ¬P y}
  have z : μ S = 0 := ae_iff.mp hp
  have n := regular_preimage D μ e hf z
  have t : ∀ᵐ x ∂μ, x ∉ {x | pansuAt D F x ∧ signed e D F x ≠ 0} ∩ F ⁻¹' S :=
    ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using n)
  filter_upwards [t,H.ae_pansu μ hf,h] with x b p q
  exact of_not_not fun d => b ⟨⟨p,q⟩,d⟩

theorem Nonsingular.separate (H : Stratified e D i c) (h : Nonsingular e D μ F)
    (hf : LocallyLipschitz F) (ha : IsPoly e a) (hb : IsPoly e b) (d : a ≠ b) :
    ∀ᵐ x ∂μ, a (F x) ≠ b (F x) := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp d
  obtain ⟨f,n⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hy)
  have k : (fun y => f (a y)) ≠ fun y => f (b y) := by
    intro m
    exact n ((map_sub _ _ _).trans (sub_eq_zero.mpr (congrFun m y)))
  filter_upwards [h.pull H hf ((ha.map f).ae_ne H μ (hb.map f) k)] with x w
  exact fun q => w (congrArg f q)

theorem Nonsingular.unique (H : Stratified e D i c) (h : Nonsingular e D μ F)
    (hf : LocallyLipschitz F) (ha : IsPoly e a) (hb : IsPoly e b)
    (eq : ∃ᵐ x ∂μ, a (F x) = b (F x)) : a = b :=
  of_not_not fun n => eq (h.separate H hf ha hb n)

end QINilpotent.PaperII.ChartPolynomial
