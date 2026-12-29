module

public import QINilpotent.PaperI.PowerWeights.Read

/-! Separating the leading tensor from the terms of strictly smaller weight in the measured Hessian. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}
variable (b : Basis τ ℝ Z) [Fintype κ]
variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [MeasurableSpace Ω]
    {μ : Measure Ω} (θ : ℝ)
    (u : Dual ℝ U →ₗ[ℝ] Estimates.Family e μ) (z : τ → Estimates.Family e μ)

noncomputable def lowerSet (w : ι → ℚ) (j k : ι) :=
  Finset.univ.filter (fun n => w j + f.w n + w k < 2)

variable {f} (h : Marks f x w)
include h

theorem Marks.read_split (l : Dual ℝ Z) (j k : ι) :
    atHeight (3 - travel θ (w j) - travel θ (w k)) (u (slot t x l j k)) =
    combination f (slot f.leading x l j k) (normalisedRows f θ u z) +
    ∑ n ∈ lowerSet f w j k, atHeight (gap θ (w j) (w k) (f.w n))
      (slot t x l j k (f.e n) • normalisedRows f θ u z (.inl n)) := by
  let r := 3 - travel θ (w j) - travel θ (w k)
  have ex : u (slot t x l j k) =
      ∑ n, slot t x l j k (f.e n) • u (reading f n) := by
    simpa only [_root_.map_sum,map_smul] using congrArg u (read_slot (x := x) f l j k).symm
  rw [ex,atHeight_sum,lowerSet,Finset.sum_filter,combination,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h₀ : slot f.leading x l j k (f.e n) =
      if w j + f.w n + w k = 2 then slot t x l j k (f.e n) else 0 := by
    change l (f.leading.T (x j) (f.e n) (x k)) = _
    rw [f.leading_layers (h.layer j) (f.in_layer rfl) (h.layer k)]
    split <;> simp [slot]
  rw [h₀,atHeight_smul]
  change slot t x l j k (f.e n) • atHeight r (u (reading f n)) =
    _ • atHeight (cost θ (f.w n)) (u (reading f n)) + _
  rcases lt_trichotomy (w j + f.w n + w k) 2 with a|a|a
  · rw [ite_eq_right a.ne,zero_smul,zero_add,ite_eq_left a,atHeight_smul]
    exact congrArg (slot t x l j k (f.e n) • ·) ((atHeight_comp _ _ _).trans
      (congrArg (fun q => atHeight q (u (reading f n))) (gap_identity θ _ _ _))).symm
  · have E : (w j:ℝ) + (f.w n:ℝ) + (w k:ℝ) = 2 := by exact_mod_cast a
    have d : r = cost θ (f.w n) := by unfold r travel cost; linarith [congrArg (θ * ·) E]
    rw [ite_eq_left a,ite_eq_right a.not_lt,add_zero,d]
  · have e₀ : slot t x l j k (f.e n) = 0 := by
      change l (t.T (x j) (f.e n) (x k)) = _
      rw [f.above_two (h.layer j) (f.in_layer rfl) (h.layer k) a,map_zero]
    rw [ite_eq_right a.ne',ite_eq_right a.not_gt,e₀,zero_smul,zero_smul,add_zero]

end QINilpotent.PaperI.Powers
