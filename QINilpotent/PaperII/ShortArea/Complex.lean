module

public import QINilpotent.PaperII.ShortArea.Real

/-! Complex-valued signed fibre sums on relatively compact Borel sets. The weight need only be measurable and integrable after multiplication by the Jacobian. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
open Complex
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
    {s W U : Set G} {a : ℝ}
    {K₀ : Set G} {r b : G → ℝ}
    {b' : G → ℂ}

noncomputable def fibreSum (e : ExpChart G L) (D : Dilations G) (F : G → G) (s : Set G)
    (b : G → ℂ) : G → ℂ := total F s (fun x => sign (signed e D F x) • b x)

include H in
theorem coordinate (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0) (m : MeasurableSet s) (k : IsCompact (closure s))
    (v : AEStronglyMeasurable b' μ) (t : IntegrableOn (fun x => signed e D F x • b' x) s μ)
    (C : ℂ →L[ℝ] ℝ) :
    Integrable (fun y => C (fibreSum e D F s b' y)) μ ∧
      (∫ x in s, C (signed e D F x • b' x) ∂μ) =
      ∫ y, C (fibreSum e D F s b' y) ∂μ := by
  have p := C.continuous.comp_aestronglyMeasurable v
  have h : IntegrableOn (fun x => C (b' x) * signed e D F x) s μ := by
    simpa only [IntegrableOn,Function.comp_def,map_smul,smul_eq_mul,mul_comm] using!
      C.integrable_comp t
  obtain ⟨q,z⟩ := real_weight (H := H) l j m k p h
  have eq : total F s (fun x => C (b' x) * sign (signed e D F x)) =ᵐ[μ]
      fun y => C (fibreSum e D F s b' y) := by
    filter_upwards [finite_regular (H := H) l j m k] with y hy
    let : Fintype (preimages F s y) := hy.fintype
    simp only [fibreSum,Area.total,tsum_fintype,_root_.map_sum,map_smul,smul_eq_mul,mul_comm]
  refine ⟨q.congr eq,?_⟩
  simpa only [Function.comp_def,map_smul,smul_eq_mul,mul_comm] using!
    z.trans (integral_congr_ae eq)

include H in
theorem complex_weight (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, x ∈ s → signed e D F x ≠ 0) (m : MeasurableSet s) (k : IsCompact (closure s))
    (v : AEStronglyMeasurable b' μ) (t : IntegrableOn (fun x => signed e D F x • b' x) s μ) :
    Integrable (fibreSum e D F s b') μ ∧
      (∫ x in s, signed e D F x • b' x ∂μ) = ∫ y, fibreSum e D F s b' y ∂μ := by
  have h := coordinate (H := H) l j m k v t
  have re := ofRealCLM.integrable_comp (h reCLM).1
  have im := ofRealCLM.integrable_comp (h imCLM).1
  have q : Integrable (fibreSum e D F s b') μ :=
    (re.add (im.mul_const I)).congr (ae_of_all _ fun _ => re_add_im _)
  have he (C : ℂ →L[ℝ] ℝ) : C (∫ x in s, signed e D F x • b' x ∂μ) =
      C (∫ y, fibreSum e D F s b' y ∂μ) := by
    rw [← C.integral_comp_comm q,← C.integral_comp_comm t]
    exact (h C).2
  exact ⟨q,Complex.ext (he reCLM) (he imCLM)⟩

end QINilpotent.PaperII.Short
