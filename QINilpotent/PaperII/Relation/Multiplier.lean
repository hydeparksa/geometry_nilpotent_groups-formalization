module

public import QINilpotent.PaperII.Relation.Cancellation
public import QINilpotent.PaperII.Relation.Support

/-! Apply the constant endomorphism to a covector in the
two Stokes terms. Both terms acquire the same scalar multiplier.
The endomorphism has real and imaginary parts J and K. -/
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

theorem weighted (H : Stratified e D i c) {r : ℂ}
    (m : Eigen C J K (block H P).toLinearMap r) (χ b : G → ℝ)
    (ζ : V →L[ℝ] ℝ) (x y : G) :
    value H C χ b (ζ.comp J) x y P + Complex.I * value H C χ b (ζ.comp K) x y P =
      r * value H C χ b ζ x y P := by
  let A := block H P
  let f (ξ : V →L[ℝ] ℝ) (R : V →L[ℝ] V) := C (area ξ ((ζ.comp R).comp A))
  let g (ξ : V →L[ℝ] ℝ) := C (area ξ (ζ.comp A))
  have eq (ξ) : f ξ J + Complex.I * f ξ K = r * g ξ := m.scalar ξ ζ
  let u := diff i e χ x
  let v := (diff i e b y).comp A
  change b y • f u J + χ x • f v J + Complex.I * (b y • f u K + χ x • f v K) =
    r * (b y • g u + χ x • g v)
  simp only [Complex.real_smul]
  linear_combination (b y : ℂ) * eq u + (χ x : ℂ) * eq v

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

theorem smooth_scalar (H : Stratified e D i c) (hf : LipschitzWith k B) (h : IsRelation e i C)
    (eig : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A → Eigen C J K A (a x))
    (hχ : smooth e χ) (hc : HasCompactSupport χ) (hb : smooth e b) (ζ : V →L[ℝ] ℝ) :
    IntegrableOn (fun x => a x * testValue H B C χ b ζ x) (tsupport χ) μ ∧
      (∫ x in tsupport χ, a x * testValue H B C χ b ζ x ∂μ) = 0 := by
  let f (R : V →L[ℝ] V) := testValue H B C χ b (ζ.comp R)
  have he : (fun x => f J x + Complex.I * f K x) =ᵐ[μ.restrict (tsupport χ)]
      (fun x => a x * testValue H B C χ b ζ x) := by
    apply ae_restrict_of_ae
    filter_upwards [eig,H.ae_block μ hf] with x hx h'
    obtain ⟨A,t⟩ := h'
    have m := hx _ t
    rw [← (compatible hf.locallyLipschitz t).1] at m
    exact weighted H m _ _ _ _ _
  obtain ⟨j,hj⟩ := stokes (μ := μ) H hf h hχ hc hb (ζ.comp J)
  obtain ⟨k,hk⟩ := stokes (μ := μ) H hf h hχ hc hb (ζ.comp K)
  refine ⟨(j.add (k.const_mul Complex.I)).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add j (k.const_mul Complex.I),integral_const_mul]
  change (∫ x in tsupport χ, f J x ∂μ) + Complex.I * (∫ x in tsupport χ, f K x ∂μ) = 0
  rw [show (∫ x in tsupport χ, f J x ∂μ) = 0 from hj,
    show (∫ x in tsupport χ, f K x ∂μ) = 0 from hk,mul_zero,zero_add]

end QINilpotent.PaperII.Relation
