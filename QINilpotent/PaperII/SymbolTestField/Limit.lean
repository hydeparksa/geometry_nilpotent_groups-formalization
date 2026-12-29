module

public import QINilpotent.PaperII.SymbolTestField.Pull

/-! Weak limits of the smoothed pullbacks on the entire collection of frames. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G → G} {τ : Form L n} {φ : Mollifier e vol} {σ : fullGroup H.horizontal}

namespace Approx

variable (H : Stratified e D i c) (φ : Mollifier e vol) (hf : LocallyLipschitz F)

noncomputable def smoothing (hf : LocallyLipschitz F) (τ : Form L n) : Approx H n where
  form _ t := if 0 < t then pull e (φ.mean H F t) (fun _ => τ) else 0
  sm _ t := by
    split
    · exact pull_smooth H (φ.smooth_at_scale H hf.continuous ‹_›)
        (u := fun _ => τ) contDiff_const
    · exact contDiff_const

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] in
theorem smoothing_closed (a : Closed e τ) : (smoothing H φ hf τ).IsClosed := by
  intro σ t
  change exterior e (if 0 < t then pull e (φ.mean H F t) (fun _ => τ) else 0) = 0
  split
  · exact pull_closed H (φ.smooth_at_scale H hf.continuous ‹_›) a
  · have eq := Forms.invariant H (0 : Form L n)
    rw [show ce e (0 : Form L n) = 0 from (differential H n).map_zero] at eq
    exact eq

theorem limit (b : Limit) (d : chainWeight e D j C) (h : formWeight e D q τ)
    (l : j ≤ q) (σ : fullGroup H.horizontal) (ψ : Kernel e) :
    (smoothing H φ hf τ).read vol b C σ ψ =
      ((∫ x in tsupport ψ.val, gradedValue e D (sample (pushChain (lift σ) _ C) τ ψ) F x
        ∂vol : ℝ) : ℂ) := by
  rw [read_apply]
  apply b.eval
  have t := φ.integral_limit H (sample_weight (push_weight (realised σ) d) h ψ)
    l (sample_cont _ _ _) hf (test_compact ψ)
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [values,LinearMap.comp_apply,observe_apply]
  simp only [Function.comp_apply,smoothValue,smoothing,ite_eq_left hr,pull]
  exact congrArg Complex.ofReal (sample_integral _ _ _ _ _)

theorem low (b : Limit) (h : formWeight e D q τ) (j : ℕ) (l : j < q)
    (C : Chain L n) (d : chainWeight e D j C) :
    (smoothing H φ hf τ).read vol b C = 0 := by
  funext σ
  apply LinearMap.ext
  intro ψ
  rw [limit H φ hf b d h l.le]
  simp only [drop_low H hf (push_weight (realised σ) d) h ψ l.ne,integral_zero,
    Complex.ofReal_zero]
  rfl

theorem same (b : Limit) (d : chainWeight e D q C) (h : formWeight e D q τ)
    (σ : fullGroup H.horizontal) (ψ : Kernel e) :
    (smoothing H φ hf τ).read vol b C σ ψ =
      ((∫ x, ψ.val x * pushChain (lift σ) _ C
        (τ.compContinuousLinearMap (pansu e D F x)) ∂vol : ℝ) : ℂ) := by
  rw [limit H φ hf b d h le_rfl]
  exact congrArg Complex.ofReal (sample_integral _ _ _ _ _)

end Approx

end SymbolTest

end QINilpotent.PaperII
