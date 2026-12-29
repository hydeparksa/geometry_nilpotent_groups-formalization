module

public import QINilpotent.PaperII.Relation.Complex
public import QINilpotent.PaperII.Relation.Bivector

/-! For a real relation supported in a summand, a real
multiplier has zero derivative along every contraction. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}

def Supported (z : Chain V 2) (E : Submodule ℝ V) :=
  ∀ ξ : V →L[ℝ] ℝ, contract z (cov ξ) ∈ E

def RelationOn (e : ExpChart G L) (i : V →ₗ[ℝ] L) (z : Chain V 2) : Prop :=
  ∀ α : Form L 1, z ((ce e α).compContinuousLinearMap i.toContinuousLinearMap) = 0

variable {z : Chain V 2} {E : Submodule ℝ V}

omit [FiniteDimensional ℝ L] in
theorem supported_eigen (s : Supported z E) {r : ℝ} (g : ∀ v ∈ E, J (A v) = r • A v) :
    Eigen (Complex.ofRealCLM.comp z) J 0 A r := by
  intro ξ
  have re : realPart (Complex.ofRealCLM.comp z) ξ = -contract z (cov ξ) := by
    have eq : Complex.reCLM.comp (Complex.ofRealCLM.comp z) = z :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [realPart,eq]
  have im : imagPart (Complex.ofRealCLM.comp z) ξ = 0 := by
    apply form_sep
    intro η
    rw [← imag_eval,map_zero]
    rfl
  dsimp only
  rw [im,re,g _ (E.neg_mem (s ξ))]
  simp

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

theorem real_derivative (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (h : RelationOn e i z) (s : Supported z E)
    {r : G → ℝ} (g : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A →
      ∀ v ∈ E, J (A v) = r x • A v)
    (bd : ∃ R : ℝ, ∀ᵐ x ∂μ, ‖r x‖ ≤ R) (ξ : V →L[ℝ] ℝ) :
    Assignment.annihilates μ e (i (contract z (cov ξ))) r := by
  let C := Complex.ofRealCLM.comp z
  have hc : IsRelation e i C := fun α =>
    (congrArg Complex.ofRealCLM (h α)).trans (map_zero _)
  have he : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A → Eigen C J 0 A (r x) := by
    filter_upwards [g] with x hx using fun _ h => supported_eigen s (hx _ h)
  obtain ⟨R,hr⟩ := bd
  have b : ∃ R : ℝ, ∀ᵐ x ∂μ, ‖(r x : ℂ)‖ ≤ R :=
    ⟨R,hr.mono fun _ k => by simpa using k⟩
  intro χ
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_zero]
  refine Eq.trans (integral_congr_ae ?_) (limit_integral H hf hi hc he b
    (test_smooth χ) (test_compact χ) ξ)
  filter_upwards with x
  rw [Complex.ofReal_mul,mul_comm]
  change _ * Complex.ofReal ((diff i e χ.val x) (contract z (cov ξ))) = _
  rw [contract_eq]
  rfl

end QINilpotent.PaperII.Relation
