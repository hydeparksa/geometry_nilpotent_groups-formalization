module

public import QINilpotent.PaperI.PowerWeights.Exponents
public import QINilpotent.PaperI.EstimatePerturb.Height

/-! Expanding a linear test of the first increment with all scalings still explicit. -/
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

theorem reconstruct (v : U) : ∑ k, reading f k v • f.e k = kept f v :=
  f.e.sum_repr _

theorem read_dual (l : Dual ℝ U) :
    ∑ k, l (f.e k) • reading f k = l.comp (kept f) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,← reconstruct f v,_root_.map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem read_slot (l : Dual ℝ Z) (j k : ι) :
    ∑ n, slot t x l j k (f.e n) • reading f n = slot t x l j k := by
  rw [read_dual]
  apply LinearMap.ext
  intro v
  change l (t.T (x j) (v - dismissed f v) (x k)) = l (t.T (x j) v (x k))
  rw [map_sub,LinearMap.sub_apply,t.middle_zero (dismissed_mem f v),sub_zero]

noncomputable def normalisedRows : κ ⊕ τ → Estimates.Family e μ :=
  Sum.elim (fun k => atHeight (cost θ (f.w k)) (u (reading f k))) (fun c => atHeight 3 (z c))

theorem normalised_kernel (k : κ) :
    combination f ((f.e.coord k).comp (dismissed f)) (normalisedRows f θ u z) = 0 := by
  let l := (f.e.coord k).comp (dismissed f)
  have he : l.comp (kept f) = 0 := by
    ext v
    simp [l,dismissed_kept]
  have zero : ∑ n, l (f.e n) • u (reading f n) = 0 := by
    simpa only [_root_.map_sum,map_smul,map_zero] using congrArg u ((read_dual f l).trans he)
  have h : atHeight 1 (∑ n, l (f.e n) • u (reading f n)) = 0 := by
    rw [zero]
    exact map_zero (heightMap _ _ _)
  rw [atHeight_sum] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun n _ => ?_
  change l (f.e n) • atHeight (cost θ (f.w n)) (u (reading f n)) = _
  rw [atHeight_smul]
  by_cases a : f.w n = 1
  · rw [a,cost_full]
  · simp [l,dismissed_low f a]

end QINilpotent.PaperI.Powers
