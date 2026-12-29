module

public import QINilpotent.PaperII.Relation.Multiplier

/-! For smooth target functions the horizontal differential of
the pullback tests the scalar multiplier. The sum of the second
terms vanishes before integration. -/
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
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

noncomputable def sample (H : Stratified e D i c) (B : G ≃ G)
    (C : Form V 2 →L[ℝ] ℂ) (a : G → ℂ) (χ : G → ℝ) (f : G → V →L[ℝ] ℝ) (x : G) :=
  a x * C (area (diff i e χ x) ((f (B x)).comp (block H (pansu e D B x))))

theorem smooth_test (H : Stratified e D i c) (hf : LipschitzWith k B) (h : IsRelation e i C)
    (eig : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A → Eigen C J K A (a x))
    (hχ : smooth e χ) (hc : HasCompactSupport χ) (hb : smooth e b) :
    IntegrableOn (sample H B C a χ (diff i e b)) (tsupport χ) μ ∧
      (∫ x in tsupport χ, sample H B C a χ (diff i e b) x ∂μ) = 0 := by
  let u := finBasis ℝ V
  let f (j : Fin (finrank ℝ V)) (x : G) :=
    a x * testValue H B C χ (field e (i (u j)) b) (coord u j) x
  have t (j) : IntegrableOn (f j) (tsupport χ) μ ∧ (∫ x in tsupport χ, f j x ∂μ) = 0 :=
    smooth_scalar H hf h eig hχ hc (hb.field H.smooth _) _
  have he : (fun x => ∑ j, f j x) =ᵐ[μ.restrict (tsupport χ)] sample H B C a χ (diff i e b) := by
    apply ae_restrict_of_ae
    filter_upwards [H.ae_block μ hf] with x hx
    obtain ⟨A,m⟩ := hx
    simp only [f,testValue,← Finset.mul_sum,sample,sum_value u H h hb _ _ _
      (compatible hf.locallyLipschitz m).2]
  have int : ∀ j ∈ Finset.univ, Integrable (f j) (μ.restrict (tsupport χ)) :=
    fun j _ => (t j).1
  refine ⟨(integrable_finsetSum _ int).congr he,?_⟩
  rw [← integral_congr_ae he,integral_finsetSum _ int]
  exact Finset.sum_eq_zero fun j _ => (t j).2

end QINilpotent.PaperII.Relation
