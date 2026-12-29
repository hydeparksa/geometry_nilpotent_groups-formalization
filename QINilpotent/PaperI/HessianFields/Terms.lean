module

public import QINilpotent.PaperI.HessianFields.Hilbert
public import QINilpotent.PaperI.HessianFields.Polynomial

/-! All terms of the two equations vary continuously in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [TopologicalSpace G]
    {f b c : G → Ω → U} {K Z : G → Ω → M} [FiniteDimensional ℝ U]

namespace Varies

theorem triple (a : Varies μ f) (j : Varies μ b) (k : Varies μ c) (T : Triple U ℝ) :
    Varies μ (fun x ω => T.T (f x ω) (b x ω) (c x ω)) :=
  (a.bilinear j T.T).bilinear k (LinearMap.id : Dual ℝ U →ₗ[ℝ] Dual ℝ U)

theorem div {u : G → Ω → ℝ} (a : Varies μ u) (r : ℝ) :
    Varies μ (fun x ω => u x ω / r) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using a.scalar r⁻¹

omit [FiniteDimensional ℝ U] in
theorem delta (h : Varies μ Z) (Y : M) :
    Varies μ (fun x ω => Powers.delta V Y (Z x ω)) := (h.sub (.fixed Y)).map V.p

omit [FiniteDimensional ℝ U] in
theorem remainder (h : Varies μ Z) (Y : M) :
    Varies μ (fun x ω => Powers.remainder V Y (Z x ω)) :=
  (h.sub (.fixed Y)).sub ((h.delta V Y).map V.s)

theorem weak (a : Varies μ f) (h : Varies μ Z) (Y : M) :
    Varies μ (fun x ω => weakTerm V p (f x ω) Y (Z x ω)) := by
  have hh := h.delta V Y
  have hr := h.sub ((hh.map V.s).scalar (1/2))
  have A := ((h.remainder V Y).map p).add
    (a.bilinear hr (((bracket M).comp V.s).compr₂ p))
  exact A.add ((a.triple a hh (tensor V p)).div 3)

theorem principal (a : Varies μ f) (k : Varies μ K) (i : U) :
    Varies μ (fun x ω => Powers.principal V p i (f x ω) (K x ω)) :=
  (k.map (secondRow V p i)).neg.add ((a.triple a (.fixed i) (tensor V p)).div 2)

theorem ordered (a : Varies μ f) (h : Varies μ Z) (Y : M) (i : U) :
    Varies μ (fun x ω => Powers.ordered V p i (f x ω) Y (Z x ω)) :=
  (((Varies.fixed i).triple a (.fixed (V.p Y)) (tensor V p)).neg.add
    (a.triple (h.delta V Y) (.fixed i) (tensor V p))).sub
      ((h.remainder V Y).map (secondRow V p i))

end Varies

end QINilpotent.PaperI.Powers
