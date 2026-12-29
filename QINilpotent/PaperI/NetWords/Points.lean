module

public import QINilpotent.PaperI.NetBases.First

/-! The logarithm of the endpoint is controlled in every fixed list of segment vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

include H
omit [IsIsometricSMul G G]

omit [FiniteDimensional ℝ V] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem controlled_mul {f g : Ω → E → G}
    (p : Controlled (fun ω x => e.exp.symm (f ω x)))
    (q : Controlled (fun ω x => e.exp.symm (g ω x))) :
    Controlled (fun ω x => e.exp.symm (f ω x * g ω x)) := by
  simpa only [ExpChart.product,e.exp.apply_symm_apply] using
    (controlled_product H.central).comp (p.pair q)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem controlled_letter {v : Ω → E → V} (h : Controlled v) :
    Controlled (fun ω x => e.exp.symm (H.horizontal.lift (v ω x))) := by
  simpa only [Horizontal.lift,e.exp.symm_apply_apply] using
    (controlled_linear H.horizontal.incl).comp h

theorem controlled_point (n : ℕ) :
    Controlled (fun _ : Ω => fun w : Fin n → V => e.exp.symm (wordPoint H (List.ofFn w))) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,wordPoint]
    exact .const (v := fun _ => e.exp.symm 1) (fun _ => le_rfl)
  | succ n ih =>
    simp only [List.ofFn_succ,wordPoint]
    exact controlled_mul H
      (f := fun (_ : Ω) (w : Fin (n+1) → V) => wordPoint H (List.ofFn (fun j : Fin n => w j.succ)))
      (g := fun (_ : Ω) (w : Fin (n+1) → V) => H.horizontal.lift (w 0))
      (ih.comp (controlled_linear (LinearMap.funLeft ℝ V (Fin.succ : Fin n → Fin (n+1)))))
      (controlled_letter H (v := fun (_ : Ω) (w : Fin (n+1) → V) => w 0)
        (controlled_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => V) 0)))

end QINilpotent.PaperI.Geometry
