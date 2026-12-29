module

public import QINilpotent.PaperI.HessianGrowth.Stationary

/-! Scalar testing identifies the box bounds on vectors with the dyadic costs in §4. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {a b d : ℝ} {f g : G → Ω → U}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {z : G → Ω → V}
variable {u : G → Ω → ℝ}

namespace Boxes

theorem cost (h : Boxes μ σ a u) (v : Varies μ u) :
    BoxCost a (sample σ v.field) := by
  intro C hc
  obtain ⟨m,K,hK,k⟩ := h C hc (LinearMap.id : Dual ℝ ℝ)
  refine ⟨K,hK,fun n x hx => ⟨(m (n,⟨x,hx⟩)).congr (v.ae _).symm,fun p hp ht => ?_⟩⟩
  exact (lp_ae _ (v.ae _)).le.trans (k (n,⟨x,hx⟩) (2^n)
    (one_le_pow₀ (by norm_num)) le_rfl p hp ht)

theorem of_rows (v : Varies μ f) (ha : 0 ≤ a)
    (h : ∀ l : Dual ℝ U, BoxCost a (sample σ (v.map l).field)) :
    Boxes μ σ a f := by
  intro C hc l
  obtain ⟨K,hK,k⟩ := h l C hc
  refine ⟨fun i => HasMoments.congr (k i.1 _ i.2.property).all ((v.map l).ae _),K,hK,
    fun i r _ hi p hp ht => ?_⟩
  exact (lp_ae _ ((v.map l).ae _)).ge.trans (((k i.1 _ i.2.property).le _ hp ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi ha) (hK.nonneg _)))

variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L] (ρ : Measure L)

theorem high (h : Boxes μ σ a u) (v : Varies μ u) (hd : a < d) :
    High (Square μ) ρ (observe ν σ e d v) :=
  (((h.cost v).weak ν (e := e) (sample_cont σ v.continuous)).strict ρ hd).high

end Boxes

end QINilpotent.PaperI.Powers
