module

public import QINilpotent.PaperI.WordComparison.Stable

/-! The two hypotheses of detection select the two instances of the same estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
    {E : Submodule ℝ U}
variable {G : Type*} [Group G] [TopologicalSpace G]
    (J : Subgroup G) (w : Dual ℝ U → G → ℝ≥0∞ → ℝ)
    {Z' : Type*} [AddCommGroup Z'] [Module ℝ Z']
    (P : Piece (third N) (fourth N) Z) (Q : Piece (fourth N) (fifth N) Z')

def Eligible (E : Submodule ℝ U) (q : H →ₗ[ℝ] Z) :=
  ∃ C : Submodule ℝ U, E ≤ C ∧ Fast V q C ∧ ModPower J w C (7/10)

theorem third_eligible (zero : ∀ g ∈ J, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w 0 g p = 0) :
    Eligible V J w E P.p := by
  refine ⟨⊤,le_top,fast_third V P,fun l hl => ?_⟩
  have he : l = 0 := LinearMap.ext fun x => (Submodule.mem_dualAnnihilator l).mp hl x
    Submodule.mem_top
  rw [he]
  exact ((PowerOn.const (.const 0 le_rfl)).raise (by norm_num : (0:ℝ) ≤ 7/10)).mono
    fun _ hg _ hp ht => (zero _ hg _ hp ht).le

include T in
theorem fourth_eligible (le : E ≤ (tensor V P.p).common)
    (power : ∀ a : ℝ, 2/3 < a → ModPower J w (tensor V P.p).common a) :
    Eligible V J w E Q.p :=
  ⟨_,le,fast_fourth V T P Q,power _ (by norm_num)⟩

theorem Eligible.reads {q : H →ₗ[ℝ] Z} (h : Eligible V J w E q) :
    Reads (tensor V q) (beta V T) (pairing V T q) E := by
  obtain ⟨_,le,hf,_⟩ := h
  exact Detection.reads V T q fun x hx => hf.last _ (V.mem x) (by rw [V.inv]; exact le hx)

end QINilpotent.PaperI.Geometry
