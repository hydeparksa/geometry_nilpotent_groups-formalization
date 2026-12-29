module

public import QINilpotent.PaperI.HessianSlow.Theorem
public import QINilpotent.PaperI.FreeModel.Substitution

/-! The symmetric generating set of short segments on the indicated axes. It also covers the case of an empty list. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}

def steps (e : ExpChart G L) (w : ι → L) : Set G :=
  insert 1 (⋃ j, (fun t : ℝ => e.exp (t • w j)) '' Icc (-1) 1)

theorem one_steps : (1 : G) ∈ steps e w := mem_insert _ _

theorem mem_steps {j : ι} {t : ℝ} (ht : |t| ≤ 1) :
    e.exp (t • w j) ∈ steps e w :=
  mem_insert_of_mem _ (mem_iUnion.mpr ⟨j,t,abs_le.mp ht,rfl⟩)

theorem inv_steps {x : G} (hx : x ∈ steps e w) : x⁻¹ ∈ steps e w := by
  rcases hx with rfl | hx
  · rw [inv_one]; exact one_steps
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
  rw [← e.neg,← neg_smul]
  exact mem_steps (by rw [abs_neg]; exact abs_le.mpr ht)

theorem compact_steps [Finite ι] : IsCompact (steps e w) := by
  unfold steps
  apply IsCompact.insert
  apply isCompact_iUnion
  intro j
  exact isCompact_Icc.image (e.exp.continuous.comp
    (continuous_id.smul (continuous_const (y := w j))))

theorem steps_line (e : ExpChart G L) (w : ι → L) (j : ι) (t : ℝ) :
    ∃ n : ℕ, e.exp (t • w j) ∈ steps e w ^ n := by
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  have hp := (abs_nonneg t).trans_lt hn
  have hh : e.exp ((t/n) • w j) ∈ steps e w := by
    refine mem_steps ?_
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact hn.le
  have he := Set.pow_mem_pow (n := n) hh
  rw [e.nat_pow,smul_smul,mul_div_cancel₀ _ hp.ne'] at he
  exact ⟨n,he⟩

end QINilpotent.PaperI.Powers
