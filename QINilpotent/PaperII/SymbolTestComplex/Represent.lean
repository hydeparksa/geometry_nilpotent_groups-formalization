module

public import QINilpotent.PaperII.SymbolTestComplex.Model
public import QINilpotent.PaperII.SymbolTestComplex.Constancy

/-! Complex cohomology and its equivariant representatives on real chains. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {u' v' : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G ≃ G}
    {f : Frame H Y μ} {τ η : Form L (n+1)}
    {R : Cohomology H n q M} {P : Gauge H n} {d : Line Y μ}
    {p : Paired f vol F q τ η}

namespace Cohomology

def Stable (R : Cohomology H n q M) (S : Submodule ℂ (M →ₗ[ℝ] ℂ)) :=
  ∀ ⦃A⦄, A ∈ operators (fullGroup H.horizontal) →
    ∀ ⦃w⦄, w ∈ S → w.comp (R.ρ.act A).toLinearMap ∈ S

def Displays (R : Cohomology H n q M) (w : M →ₗ[ℝ] ℂ) (τ η : Form L (n+1)) :=
  ∀ B, w (R.cls B) = B.val τ + Complex.I * B.val η

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem display (R : Cohomology H n q M) (w : M →ₗ[ℝ] ℂ) :
    ∃ τ ∈ cocycles H (n+1) q, ∃ η ∈ cocycles H (n+1) q, R.Displays w τ η := by
  obtain ⟨τ,a,t⟩ := R.test (Complex.reLm.comp w)
  obtain ⟨η,b,u⟩ := R.test (Complex.imLm.comp w)
  refine ⟨τ,a,η,b,fun B => ?_⟩
  rw [← t,← u,LinearMap.comp_apply,LinearMap.comp_apply,mul_comm]
  exact (Complex.re_add_im _).symm

noncomputable def sample {q : ℕ} (P : Gauge H n) (B : Chain L (n+1))
    (σ : fullGroup H.horizontal) (A : L →L[ℝ] L) (τ : Form L (n+1)) :=
  pushChain (lift σ) _ (P.P (cut H _ q B)) (τ.compContinuousLinearMap A)

omit [BorelSpace G] [MeasurableSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem Displays.sampled (t : R.Displays w τ η) (P : Gauge H n) (B : Chain L (n+1))
    (σ : fullGroup H.horizontal) (m : Realises H a A) :
    w (R.ρ.act (operator a) (R.ρ.act (operator σ.val) (R.project P B))) =
    sample (q := q) P B σ A τ + Complex.I * sample (q := q) P B σ A η := by
  unfold project
  rw [LinearMap.comp_apply,← R.transform (realised σ),← R.transform m,t]
  rfl

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem integral (p : Paired f vol F q τ η) (B : Chain L (n+1))
    (σ : fullGroup H.horizontal) (ψ : Kernel e) :
    p.U B σ ψ =
      ((∫ x, ψ.val x * sample (q := q) p.re.proj B σ (pansu e D F x) τ ∂vol : ℝ) : ℂ) +
      Complex.I * ((∫ x, ψ.val x * sample (q := q) p.re.proj B σ (pansu e D F x) η ∂vol : ℝ) : ℂ) := by
  rw [p.apply,p.re.row,p.im.row,← p.same]
  rfl

end Cohomology

end SymbolTest

end QINilpotent.PaperII
