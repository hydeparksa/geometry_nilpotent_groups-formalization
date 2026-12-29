module

public import QINilpotent.PaperI.PowerMark.Theorem

/-! The box bounds depend only on the lengths assigned to the letters and the orders of the scalar readings on their physical images. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {S : Action G (Hilbert μ)}
    {m : ι → U} {T : Triple U ℝ} {u : Dual ℝ U → G → Hilbert μ}
    {σ : DyadicLaw G} {a : ι → ℝ} {d : ℝ}
    (sys : System S e (fun j => i (v j)) m T u)
    (letters : Letters σ e (fun j => i (v j)) a)

namespace System

include H sys letters in
theorem row_box (l : Dual ℝ U)
    (h : ∀ j, ∃ b : ℝ, a j*b ≤ d ∧
      RayPower e (fun x p => size p (u l x)) (i (v j)) b) :
    BoxCost d (sample σ (sys.R.row l)) := by
  refine box_of_rays H v letters sys.R.P (sys.R.row_add l) (sys.R.regular l) ?_
  rw [sys.rows]
  exact h

include H letters in
theorem box (hd : 0 ≤ d)
    (h : ∀ l j, ∃ b : ℝ, a j*b ≤ d ∧
      RayPower e (fun x p => size p (u l x)) (i (v j)) b) :
    Boxes μ σ d sys.R.f :=
  Boxes.of_rows sys.R.first hd (fun l => sys.row_box H v letters l (h l))

include H letters in
theorem quotient (D : Submodule ℝ U) (hd : 0 ≤ d)
    (h : ∀ l ∈ D.dualAnnihilator, ∀ j, ∃ b : ℝ, a j*b ≤ d ∧
      RayPower e (fun x p => size p (u l x)) (i (v j)) b) :
    Boxes μ σ d (fun x ω => outside D (sys.R.f x ω)) := by
  apply Boxes.of_rows (sys.R.first.map (outside D)) hd
  intro l
  let l' := l.comp (outside D)
  have he : l' ∈ D.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun x hx => by
      unfold l'
      rw [LinearMap.comp_apply,outside_kill hx,map_zero]
  exact sys.row_box H v letters l' (h l' he)

end System

end QINilpotent.PaperI.Powers
