module

public import QINilpotent.PaperI.BoxDomain.Uniform

/-! Contractions which act by a scalar on each weight form a monoid with uniformly bounded norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι]
variable {d t : ℝ} {A : V →ₗ[ℝ] V}

def Contracts (A : V →ₗ[ℝ] V) :=
  ∀ s ∈ levels f, ∃ a : ℝ, |a| ≤ 1 ∧ ∀ x ∈ f.layer s, A x = a • x


theorem contracts_id : Contracts f LinearMap.id := by
  intro s _
  exact ⟨1,by simp,fun x _ => by simp⟩

variable {f} {B : V →ₗ[ℝ] V}

theorem Contracts.comp (h : Contracts f A) (k : Contracts f B) : Contracts f (A.comp B) := by
  intro s hs
  obtain ⟨a,ha,pa⟩ := h s hs
  obtain ⟨b,hb,pb⟩ := k s hs
  refine ⟨b*a,?_,fun x hx => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hb ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [LinearMap.comp_apply,pb _ hx,map_smul,pa _ hx,smul_smul]

theorem Contracts.commutes (h : Contracts f A) (k : IsBlock f B) :
    A.comp B = B.comp A := by
  refine f.e.ext fun j => ?_
  obtain ⟨a,_,ha⟩ := h _ (mem_levels f j)
  have he := f.in_layer (i := j) rfl
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ha _ (k _ _ he),ha _ he,map_smul]

variable [FiniteDimensional ℝ V]

theorem Contracts.norm (h : Contracts f A) (x : V) :
    ‖A x‖ ≤ pieceBound f * ‖x‖ := by
  simpa only [mul_one] using by_pieces f A zero_le_one (by
    intro s hs v hv
    obtain ⟨a,ha,pa⟩ := h s hs
    rw [pa v hv,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)) x

end QINilpotent.PaperI.Geometry
