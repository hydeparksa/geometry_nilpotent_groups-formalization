module

public import QINilpotent.PaperI.NetWords.Arc

/-! An induction on word complexity transports the polynomial modulus to lifted logarithmic endpoints. -/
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
variable {Ω E : Type*} [NormedAddCommGroup E]
variable {K : ℝ≥0} {f : Ω → E → G → V}
    (ctrl : Controlled (fun ω (p : E × L) => f ω p.1 (e.exp p.2)))
    (lip : ∀ ω x, LipschitzWith K (f ω x))

include H ctrl lip in
theorem controlled_travel {n : ℕ} {w : Ω → E → Fin n → V} (h : Controlled w) :
    Controlled (fun ω x => e.exp.symm (travel H (f ω x) (List.ofFn (w ω x)))) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,travel]
    exact .const (v := fun _ => e.exp.symm 1) (fun _ => le_rfl)
  | succ n ih =>
    let tail := fun ω x => fun j : Fin n => w ω x j.succ
    let v := fun ω x => w ω x 0
    have hc : Controlled tail :=
      (controlled_linear (LinearMap.funLeft ℝ V (Fin.succ : Fin n → Fin (n+1)))).comp h
    have hv : Controlled v :=
      (controlled_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => V) 0)).comp h
    let g := fun ω x => wordPoint H (List.ofFn (tail ω x))
    have hg : Controlled (fun ω x => e.exp.symm (g ω x)) := (controlled_point H n).comp hc
    simp only [List.ofFn_succ,travel]
    exact controlled_mul H (f := fun ω x => travel H (f ω x) (List.ofFn (tail ω x)))
      (g := fun ω x => arc H (f ω x ∘ path H.horizontal (g ω x) (v ω x)) 1)
      (ih hc) (controlled_segment_arc H ctrl lip hg hv)

end QINilpotent.PaperI.Geometry
