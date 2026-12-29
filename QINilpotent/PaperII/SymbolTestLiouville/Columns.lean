module

public import QINilpotent.PaperII.SymbolTestLiouville.Liouville
public import QINilpotent.PaperII.Automorphisms.Bounds

/-! The measured column at the identity frame. Its coefficient has bounded
range almost everywhere, by the compact range of the horizontal block. -/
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
    {J K : ℝ≥0} {F : G ≃ G}
variable {f : Frame H Y μ} {τ : Form L (n+1)}

open Metric

noncomputable def sampled (B : Chain L (n+1)) (τ : Form L (n+1)) (A : L →L[ℝ] L) :=
  B (τ.compContinuousLinearMap A)

theorem sampled_cont (B : Chain L (n+1)) (τ : Form L (n+1)) :
    Continuous (sampled B τ) :=
  B.continuous.comp (smooth_pull (contDiff_const (c := τ)) contDiff_id).continuous

theorem sampled_bound (H : Stratified e D i c) (vol : Measure G) [IsHaarMeasure vol]
    (hf : LipschitzWith K F) (hi : LipschitzWith J F.symm) (B : Chain L (n+1))
    (τ : Form L (n+1)) :
    ∃ C, ∀ᵐ x ∂vol, ‖sampled B τ (pansu e D F x)‖ ≤ C := by
  obtain ⟨R,_,d⟩ := Energy.block_bound H K
  obtain ⟨C,c⟩ := (isCompact_closedBall (0 : V →L[ℝ] V) R).exists_bound_of_continuousOn
    ((sampled_cont B τ).comp (extend_cont H)).continuousOn
  refine ⟨C,?_⟩
  filter_upwards [Energy.full_blocks H vol hf hi] with x p
  obtain ⟨a,_,m⟩ := p
  have t := d F hf x
  rw [block_operator H hf m] at t
  have y := c (operator a) (by rwa [mem_closedBall,dist_zero_right])
  rwa [Function.comp_apply,extend_eq (block_realises H hf hi m)] at y

namespace Data
variable (h : Data f vol F q τ)

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem represents (d : B ∈ cycles e D n q) :
    Represents vol (h.U B 1) (fun x => sampled B τ (pansu e D F x)) := by
  intro φ
  rw [h.row,lift_one,cut_on H d.2,Gauge.identity h.proj d.1]
  rfl

end Data

end SymbolTest

end QINilpotent.PaperII
