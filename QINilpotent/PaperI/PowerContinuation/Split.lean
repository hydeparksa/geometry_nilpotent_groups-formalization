module

public import QINilpotent.PaperI.PowerExpansion.Theorem

/-! The initial expansion separates the directions with a strict gain from the possibly slow directions. No adapted basis for the latter is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {x : ι → U} {w : ι → ℚ} [Fintype κ] {f : Flag.Frame t κ}
    {B : Submodule ℝ U} {θ φ γ ε : ℝ}

noncomputable def initialVector (f : Flag.Frame t κ) (B : Submodule ℝ U) : κ ⊕ κ → U :=
  Sum.elim (fun k => f.e k - outside B (f.e k)) f.e

noncomputable def initialRead (f : Flag.Frame t κ) (B : Submodule ℝ U) :
    κ ⊕ κ → Dual ℝ U :=
  Sum.elim f.e.coord (fun k => (f.e.coord k).comp (outside B))

theorem initial_sum (f : Flag.Frame t κ) (B : Submodule ℝ U) (v : U) :
    ∑ k, initialRead f B k v • initialVector f B k = v := by
  rw [Fintype.sum_sum_type]
  simp only [initialVector,initialRead,Sum.elim_inl,Sum.elim_inr,LinearMap.comp_apply,
    Basis.coord_apply,smul_sub,Finset.sum_sub_distrib,Basis.sum_repr]
  rw [← show ∑ k, (f.e.repr v k) • outside B (f.e k) = outside B v by
    simpa only [_root_.map_sum,map_smul] using congrArg (outside B) (f.e.sum_repr v),
    sub_add_cancel]

noncomputable def initialCost (γ θ : ℝ) : κ ⊕ κ → ℝ :=
  Sum.elim (fun _ => cap θ) (fun _ => γ * cap θ)

omit [Fintype κ]
variable (h : Marks f x w) (hθ : 0 < θ) (hg : γ < 1)
    (margin : (2+γ)*cap θ < 3) (off : TwoSlow t B)

include hθ hg in
theorem initial_le (k : κ ⊕ κ) : initialCost γ θ k ≤ cap θ := by
  have hp : 0 < cap θ := by unfold cap; positivity
  cases k
  · exact le_rfl
  · exact mul_le_of_le_one_left hp.le hg.le

include hθ hg off in
theorem initial_pair (f : Flag.Frame t κ) (k n : κ ⊕ κ) {y : U}
    (ne : t.T (initialVector f B k) (initialVector f B n) y ≠ 0) :
    initialCost γ θ k + initialCost γ θ n ≤ (1+γ)*cap θ := by
  have hp : 0 < cap θ := by unfold cap; positivity
  cases k <;> cases n
  · exact (ne (off.first _ (inside _ _) _ (inside _ _) y Submodule.mem_top)).elim
  all_goals simp only [initialCost,Sum.elim_inl,Sum.elim_inr]; nlinarith

end QINilpotent.PaperI.Powers
