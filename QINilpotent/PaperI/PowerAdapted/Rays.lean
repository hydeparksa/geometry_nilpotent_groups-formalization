module

public import QINilpotent.PaperI.PowerContinuation.Windows

/-! The directions with a common flow power form a vector space. Apply the finite-family word identity with the whole real time line as index set. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G : Type*} [Group G] {D J : Subgroup G} {w : G → ℝ≥0∞ → ℝ}
    (l : Length D w) {a : ℝ}

def within (l : Length D w) (a : ℝ) : Subgroup (ℝ → G) where
  carrier := {g | (∀ t, g t ∈ D) ∧ ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, |t| ≤ R → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      w (g t) p ≤ K p * R ^ a}
  one_mem' := by
    refine ⟨fun _ => D.one_mem,0,?_,fun R _ t _ p hp ht => ?_⟩
    · exact Allowance.const 0 le_rfl
    · simp [l.one _ hp ht]
  inv_mem' := by
    rintro g ⟨hg,K,hK,k⟩
    refine ⟨fun t => D.inv_mem (hg t),K,hK,fun R hr t ht p hp he => ?_⟩
    rw [Pi.inv_apply,l.inv (hg t) _ hp he]
    exact k R hr t ht p hp he
  mul_mem' := by
    rintro g h ⟨hg,K,hK,k⟩ ⟨hh,L,hL,j⟩
    refine ⟨fun t => D.mul_mem (hg t) (hh t),_,hK.add hL,fun R hr t ht p hp he => ?_⟩
    rw [add_mul]
    exact (l.mul (hg t) (hh t) _ hp he).trans (add_le_add (k R hr t ht p hp he) (j R hr t ht p hp he))

variable [TopologicalSpace G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {N : Submodule ℝ L} (m : e.matches D N)

include m in
theorem within_lines {X : L} (hx : X ∈ N) (pw : RayPower e w X a) :
    Families.Lines e (within l a) (fun t : ℝ => t • X) := by
  intro b
  refine ⟨fun t => (m _).mpr (N.smul_mem b (N.smul_mem t hx)),?_⟩
  obtain ⟨K,hK,k⟩ := pw
  let c := max 1 |b|
  have hc : 1 ≤ c := le_max_left _ _
  have hp : 0 < c := by linarith
  refine ⟨_,hK.scale (by positivity : 0 ≤ c^a),fun r hr t ht p hq he => ?_⟩
  have B := k (c*r) (one_le_mul_of_one_le_of_one_le hc hr) (b*t)
    (by rw [abs_mul]; exact mul_le_mul (le_max_right _ _) ht (abs_nonneg _) hp.le) p hq he
  simp only [smul_smul]
  simpa only [Real.mul_rpow hp.le (by linarith : 0 ≤ r),mul_assoc,mul_left_comm] using B

end QINilpotent.PaperI.Powers
