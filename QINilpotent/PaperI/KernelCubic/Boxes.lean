module

public import QINilpotent.PaperI.HessianGrowth.Triple
public import QINilpotent.PaperI.LoopEquations.Paid
public import QINilpotent.PaperI.OrderedDiagonal.Basis

/-! A scalar incoming box controls every linear function of that entry.
We use the same height before and after the passage to real coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : DyadicLaw G} {X : L} {S : Action G (Hilbert μ)}
    {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {R : Powers.Potential S T} {B : Coefficients Ω U}

theorem scalar_boxes {t : ℝ} {u : G → Ω → ℝ} (v : Varies μ u)
    (ht : 0 ≤ t) (h : BoxCost t (sample σ v.field)) : Boxes μ σ t u := by
  intro K hK l
  obtain ⟨C,hC,k⟩ := h K hK
  have b : WithPower μ (fun i : ℕ × K => (2:ℝ)^i.1) t
      (fun i => u (σ.act i.1 i.2)) := by
    refine ⟨fun i => HasMoments.congr (k i.1 _ i.2.property).all (v.ae _),C,hC,
      fun i r _ hi p hp hu => ?_⟩
    exact (lp_ae _ (v.ae _)).ge.trans (((k i.1 _ i.2.property).le _ hp hu).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi ht) (hC.nonneg _)))
  exact (b.scale (l 1)).congr fun _ => Eventually.of_forall fun _ => by
    dsimp only
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem times {s t : ℝ} {u v : G → Ω → ℝ} (h : Boxes μ σ s u) (k : Boxes μ σ t v) :
    Boxes μ σ (s+t) (fun g ω => u g ω * v g ω) :=
  h.bilinear k (LinearMap.mul ℝ ℝ)

omit [Group G] in
theorem product_varies [IsProbabilityMeasure μ] {u v : G → Ω → ℝ}
    (h : Varies μ u) (k : Varies μ v) :
    Varies μ (fun g ω => u g ω * v g ω) := h.smul k

theorem product_derivative [IsProbabilityMeasure μ] {u v x y : G → Ω → ℝ}
    (h : Differentiates μ e X u x) (k : Differentiates μ e X v y) :
    Differentiates μ e X (fun g ω => u g ω * v g ω)
      (fun g ω => x g ω * v g ω + u g ω * y g ω) :=
  h.bilinear k (LinearMap.mul ℝ ℝ)

end Kernels

end QINilpotent.PaperI
