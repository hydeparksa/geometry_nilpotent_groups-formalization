module

public import QINilpotent.PaperI.AreaCurl.Consequences

/-! A comparison potential that factors through the two commuting images gives an exact curl identity before estimating individual terms. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {H : Stratified e δ i c} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
    {Y Z : L} {s d : ℝ} {F K F' K' : G → Ω → ℝ}

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U} {a : ℝ}

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [SFinite ν] [ν.IsMulRightInvariant]
    (I : Letter e σ S Y a) (J : Letter e σ S Z (2*s))

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [SFinite ν] [ν.IsMulRightInvariant]
    [IsTopologicalGroup G] [MeasurableSpace L] in
theorem test_scalar {u : G → Hilbert μ} (hc : Continuous u) (b : ℝ) (φ : Kernel e) :
    pair ν _ (hc.const_smul b) φ = b • pair ν _ hc φ := by
  rw [pair_apply,pair_apply,← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun g => smul_comm (φ.val g) b (u g))

include I J in
theorem Curl.potential {M : G → Ω → ℝ} (m : Varies μ M) (u : Varies μ F) (w : Varies μ K)
    (du : ∀ x, Rate μ (fun t => M (x * e.exp (t • Y))) (M x) (F x))
    (dw : ∀ x, Rate μ (fun t => M (x * e.exp (t • Z))) (M x) (K x))
    (comm : ∀ n, Crosses e Y Z (sample σ m.field n)) :
    Curl H ν σ μ Y Z s (a-s) F K := by
  refine ⟨_,_,sample_cont σ u.continuous,sample_cont σ w.continuous,fun _ _ => u.ae _,
    fun _ _ => w.ae _,?_⟩
  suffices he : D (stratifiedLaw H) Z (observe ν σ e s u) =
      D (stratifiedLaw H) Y (observe ν σ e (a-s) w) by
    change High (Square μ) _ (D (stratifiedLaw H) Z (observe ν σ e s u) -
      D (stratifiedLaw H) Y (observe ν σ e (a-s) w))
    rw [he,sub_self]
    exact High.zero (squareCosts μ) _
  funext n
  apply LinearMap.ext
  intro φ
  have hh := (comm n).curl ν (stratifiedLaw H) (m.regular.comp (σ.cont _))
    ((u.regular.comp (σ.cont n)).smul (continuous_const (y := (2^n:ℝ)^a)))
    ((w.regular.comp (σ.cont n)).smul (continuous_const (y := (2^n:ℝ)^(2*s))))
    (sample_rate σ I m u du n) (sample_rate σ J m w dw n) φ
  erw [test_scalar (sample_cont σ u.continuous n),
    test_scalar (sample_cont σ w.continuous n)] at hh
  have ht := congrArg (fun x : Hilbert μ => ((2^n:ℝ)^(a+s))⁻¹ • x) hh
  simp only [smul_smul,balance_height,add_sub_cancel_left,show a+s-2*s = a-s by ring] at ht
  rw [D_apply,D_apply]
  exact congrArg Neg.neg ht

include I J in
theorem Curl.third [FiniteDimensional ℝ U] (hY : Equations R e Y A) (hZ : Equations R e Z B)
    (comm : ∀ n, Crosses e Y Z (sample σ R.third.field n)) :
    Curl H ν σ μ Y Z s (a-s)
      (fun g ω => R.main A.i g ω + R.error A g ω)
      (fun g ω => R.main B.i g ω + R.error B g ω) :=
  .potential I J R.third ((R.main_varies _).add hY.error) ((R.main_varies _).add hZ.error)
    hY.dM hZ.dM comm

end QINilpotent.PaperI.Areas
