module

public import QINilpotent.PaperI.DetectRays.Summation
public import QINilpotent.PaperI.LengthCost.Principal

/-! Strict gains for scalar lengths depend only on the ordinary first coordinate of the direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

variable {G : Type*} [Group G] {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w)
    {L : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    [FiniteDimensional ℝ L] (raw : ∀ X, RayPower e w X 1) {X Y : L}

include l C raw in
theorem derived_gain (hd : X-Y ∈ series C 1)
    (gain : Below 1 (fun t => w (e.exp (t • Y)))) :
    Below 1 (fun t => w (e.exp (t • X))) := by
  have mt : e.matches (⊤ : Subgroup G) ⊤ := fun _ => iff_of_true (Subgroup.mem_top _) Submodule.mem_top
  have h := l.principal C mt ({()} : Finset Unit) (Submodule.mem_top (x := Y))
    (raw Y) zero_lt_one 1 (fun _ => X-Y) (fun _ => 1) (fun _ => 1)
    (fun _ _ => ⟨Submodule.mem_top,zero_le_one,1/2,l.ray_half C raw hd,by norm_num⟩)
  simp only [Finset.sum_singleton,Real.rpow_one,one_mul,smul_sub,add_sub_cancel] at h
  exact h.symm.transfer gain

end QINilpotent.PaperI.Geometry
