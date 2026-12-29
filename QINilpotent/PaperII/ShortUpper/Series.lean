module

public import QINilpotent.PaperII.ShortUpper.Filter

/-! Finite expansions for dexp and its inverse preserve the layer bound. This proves the required triangularity of the contact equation without a choice of Bernoulli coefficients. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Stratified
variable {G N M V A : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart N M} {D : Dilations N} {j : V →ₗ[ℝ] M} {c : ℕ}
    {Q : Stratified e D j c} {w : G → M} {f g : G → ℂ}
    {n k : ℕ} {a : G → A}
variable [MeasurableSpace G] {μ : Measure G} {X Y : G → M}
variable [FiniteDimensional ℝ M]

namespace Velocity

theorem ad_pow (h : Velocity Q w a μ X) (r : ℕ) :
    Velocity Q w a μ (fun x => (e.ad (-(w x)) ^ r) (X x)) := by
  induction r with
  | zero => exact h
  | succ k ih =>
    simp only [pow_succ']
    change Velocity Q w a μ (fun x => e.ad (-w x) ((e.ad (-w x)^k) (X x)))
    simpa only [neg_one_smul,map_neg,_root_.neg_apply] using ih.bracket.scale (-1)

theorem dexp (h : Velocity Q w a μ X) : Velocity Q w a μ (fun x => e.dexp (w x) (X x)) := by
  simp_rw [Q.central.dexp_series]
  exact sum _ fun k _ => (h.ad_pow k).scale _

theorem tail_pow (h : Velocity Q w a μ X) (r : ℕ) :
    Velocity Q w a μ (fun x => ((1 - e.dexp (w x) : M →L[ℝ] M)^r) (X x)) := by
  induction r with
  | zero => exact h
  | succ k ih =>
    simp only [pow_succ']
    exact ih.sub ih.dexp

theorem psi (h : Velocity Q w a μ X) : Velocity Q w a μ (fun x => e.psi (w x) (X x)) := by
  simp_rw [Q.central.psi_series]
  exact sum _ fun k _ => h.tail_pow k

theorem contact (v : M) (b : A → M) :
    Velocity Q w a μ (fun x => contactValue e v (w x) (b (a x))) :=
  ((coefficient (Q := Q) (w := w) (a := a) (μ := μ) (fun _ => v)).bracket).add
    (coefficient b).psi

end Velocity

end QINilpotent.PaperII.Short
