module

public import QINilpotent.PaperII.Planes.Unit
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! An orthogonal projection preserves length precisely on its plane.
When it preserves lengths on the range of a frame, its determinant
computes the volume of the inverse image of a ball under that frame. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A B : E →ₗ[ℝ] V} {p q : V →ₗ[ℝ] E}

structure Projects (A : E →ₗ[ℝ] V) (T : Submodule ℝ E) : Prop where
  bound : ∀ x, ‖A x‖ ≤ ‖x‖
  exact_on : ∀ x, ‖A x‖ = ‖x‖ ↔ x ∈ T

omit [FiniteDimensional ℝ V] in
theorem Projects.injective (h : Projects A (LinearMap.range p)) (i : Function.Injective p) :
    Function.Injective (A.comp p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have z := (h.exact_on (p x)).mpr (LinearMap.mem_range_self _ x)
  rw [show A (p x) = 0 from hx,norm_zero,eq_comm,norm_eq_zero] at z
  exact i (z.trans (map_zero p).symm)

theorem Projects.nonzero (h : Projects A (LinearMap.range p)) (i : Function.Injective p) :
    (A.comp p).det ≠ 0 := by
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  exact h.injective i

def window (p : V →ₗ[ℝ] E) (r : ℝ) : Set V := {x | ‖p x‖ ≤ r}

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsAddHaarMeasure μ] (r : ℝ)

theorem window_vol {a : V →ₗ[ℝ] V} (z : a.det ≠ 0) :
    μ (window a r) = ENNReal.ofReal |a.det⁻¹| * μ (closedBall 0 r) := by
  simpa only [window,Set.preimage,mem_closedBall,dist_zero_right] using
    μ.addHaar_preimage_linearMap z (closedBall 0 r)

theorem Projects.volume (h : Projects A (LinearMap.range p)) (i : Function.Injective p)
    (t : (A.comp p).det = (A.comp q).det) : μ (window (A.comp q) r) = μ (window p r) := by
  have e : window (A.comp p) r = window p r := by
    ext x
    simp only [window,mem_ofPred_eq,LinearMap.comp_apply,
      (h.exact_on (p x)).mpr (LinearMap.mem_range_self _ x)]
  rw [← e,window_vol μ r (h.nonzero i),window_vol μ r (t ▸ h.nonzero i : (A.comp q).det ≠ 0),t]

end QINilpotent.PaperII.Planes
