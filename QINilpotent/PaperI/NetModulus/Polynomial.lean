module

public import QINilpotent.PaperI.NetModulus.Linear

/-! Polynomial coordinate changes preserve both bounds, uniformly in the parameters. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]
    {f : Ω → E → F} {g : Ω → E → U} {h : Ω → F → U}
    [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem controlled_smul : Controlled (fun _ : Ω => fun p : ℝ × E => p.1 • p.2) := by
  refine Controlled.of_lip (d := 2) (fun _ => smul_zero _) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR ω x y hx hy
  rw [Prod.norm_def] at hx hy
  have hp : 0 ≤ R := by linarith
  have a : dist (x.1 • x.2) (x.1 • y.2) ≤ R * dist x y := by
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,Prod.dist_eq]
    exact mul_le_mul (max_le_iff.mp hx).1 (le_max_right _ _) dist_nonneg hp
  have b : dist (x.1 • y.2) (y.1 • y.2) ≤ R * dist x y := by
    rw [dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm,mul_comm,Prod.dist_eq]
    exact mul_le_mul (max_le_iff.mp hy).2 (le_max_left _ _) dist_nonneg hp
  refine (dist_triangle _ (x.1 • y.2) _).trans ((add_le_add a b).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Controlled.add {u v : Ω → E → F} (p : Controlled u) (q : Controlled v) :
    Controlled (fun ω x => u ω x + v ω x) := by
  apply Controlled.comp (f := fun ω x => (u ω x,v ω x))
    (h := fun _ z => z.1 + z.2) _ (p.pair q)
  refine Controlled.of_lip (d := 1) (fun _ => zero_add _) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR ω x y _ _
  rw [pow_one,Prod.dist_eq]
  refine (dist_add_add_le _ _ _ _).trans ?_
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans (by
    rw [← two_mul]; exact mul_le_mul_of_nonneg_right hR (by positivity))

variable [FiniteDimensional ℝ E]
theorem controlled_polynomial {A : E → F} (p : PolynomialMap A) :
    Controlled (fun _ : Ω => A) := by
  induction p with
  | const v => exact .const (v := fun _ => v) (fun _ => le_rfl)
  | add _ _ h k => exact h.add k
  | factor c _ h => exact controlled_smul.comp ((controlled_linear c).pair h)

end QINilpotent.PaperI.Geometry
