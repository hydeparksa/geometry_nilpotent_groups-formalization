module

public import QINilpotent.PaperII.Sobolev.Right
public import QINilpotent.PaperII.Weak.LocalPairing

/-! Compact smooth tests in L². Separation follows by working in
the exponential chart. The weak derivative is defined by the
integration by parts identity against these tests. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Sobolev
open OrthogonalAction

variable {G : Type*} [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ]
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : smoothLaw e)

noncomputable def test (φ : Kernel e) : Square μ :=
  ((test_cont φ).memLp_of_hasCompactSupport (test_compact φ)).toLp _

theorem test_ae (φ : Kernel e) : (test μ φ : G → ℝ) =ᵐ[μ] φ.val :=
  MemLp.coeFn_toLp _

theorem inner_test (φ : Kernel e) (u : Square μ) :
    ⟪test μ φ,u⟫ = ∫ g, φ.val g * u g ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_ae μ φ] with x hx
  rw [Real.inner_apply,hx]

theorem test_integrable (φ : Kernel e) (u : Square μ) :
    Integrable (fun g => φ.val g * u g) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (test μ φ) u).congr
  filter_upwards [test_ae μ φ] with x hx
  rw [Real.inner_apply,hx]

theorem test_ext [FiniteDimensional ℝ L] {u w : Square μ}
    (eq : ∀ φ : Kernel e, ⟪test μ φ,u⟫ = ⟪test μ φ,w⟫) : u = w := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  apply Lp.ext
  exact test_pairings_ext (e := e) ((Lp.memLp u).locallyIntegrable (by norm_num))
    ((Lp.memLp w).locallyIntegrable (by norm_num)) (by simpa only [inner_test] using eq)

variable [IsTopologicalGroup G]

def WeakDerivative (v : L) (u w : Square μ) : Prop :=
  ∀ φ : Kernel e, ⟪test μ φ,w⟫ = -⟪test μ (testField law univ v φ),u⟫

theorem weak_iff (v : L) (u w : Square μ) :
    WeakDerivative μ law v u w ↔ ∀ φ : Kernel e,
      (∫ g, φ.val g * w g ∂μ) = -(∫ g, field e v φ.val g * u g ∂μ) := by
  simp only [WeakDerivative,inner_test,testField_val]

end Sobolev
end QINilpotent.PaperII
