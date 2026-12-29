module

public import QINilpotent.PaperI.VelocityLimits.Strong

/-! An orbit difference quotient is an average of translates of its derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {a : L} {x y : Hilbert μ}
    (T : Spatial S) (strong : S.Strong)

include strong

theorem orbit_average (h : S.HasD e a x y) (t : ℝ) (ht : t ≠ 0) :
    t⁻¹ • (S.T (e.exp (t • a)) x - x) =
    ∫ s : ℝ in 0..1, S.T (e.exp ((s*t) • a)) y := by
  let w (s : ℝ) := S.T (e.exp ((s*t) • a)) y
  have hc : Continuous w := (strong y).comp
    (e.exp.continuous.comp ((continuous_id.mul continuous_const).smul continuous_const))
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => S.T (e.exp ((r*t) • a)) x) (t • w s) s := by
    simpa only [one_mul,Function.comp_def,w] using
      (h.line (s*t)).scomp s ((hasDerivAt_id' s).mul_const t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (fun s => t • w s) from (continuous_const (y := t)).smul hc).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul,one_mul,zero_mul,zero_smul,e.zero,S.one] at he
  rw [← he,inv_smul_smul₀ ht]

include T

theorem Spatial.orbit_bound (h : S.HasD e a x y) (hy : All y) (t : ℝ) (ht : t ≠ 0)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hu : p ≠ ∞) :
    t⁻¹ • (S.T (e.exp (t • a)) x - x) ∈ Level μ p (size p y) := by
  rw [orbit_average strong h t ht]
  apply average_bound hp
    ((strong y).comp (e.exp.continuous.comp
      ((continuous_id.mul continuous_const).smul continuous_const)))
  intro s
  rw [← T.size_eq (e.exp ((s*t) • a))]
  exact mem_level (T.all _ hy _ hu)

end QINilpotent.PaperI.Scaling
