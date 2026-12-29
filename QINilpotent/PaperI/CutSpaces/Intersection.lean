module

public import QINilpotent.PaperI.CutSpaces.Tower

/-! The unremoved vectors are exactly the invariants. Separability of the Hilbert space is unnecessary. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Action G E}
variable [CompleteSpace E]
variable [TopologicalSpace G] [SecondCountableTopology G]
namespace Tower
open TopologicalSpace Subgroup
variable (S : Action G E)

theorem fixed_le (i : ℕ) : (Space.fixed S ⊤).W ≤ (R S i).W := by
  induction i with
  | zero => exact le_top
  | succ i ih =>
    intro x hx
    refine ⟨ih hx, ((slice S i).W.starProjection_apply_eq_zero_iff).mp ?_⟩
    apply (piece S i).2.no_fixed ((slice S i).mem x)
    rw [← Space.comm, (Space.mem_fixed _ _).mp hx _ (Subgroup.mem_top _)]

theorem central_fix (hS : ∀ x : E, Continuous fun g => S.T g x) {x : E}
    (h : ∀ i, x ∈ (R S i).W) (n : ℕ) :
    x ∈ (Space.fixed S (upperCentralSeries G n)).W := by
  induction n with
  | zero =>
    rw [Space.mem_fixed, upperCentralSeries_zero]
    simp
  | succ n ih =>
    let Z : Set G := upperCentralSeries G (n+1)
    rw [Space.mem_fixed]
    intro z hz
    refine (denseRange_denseSeq Z).induction_on (p := fun g => S.T (g : G) x = x)
      ⟨z,hz⟩ (isClosed_eq ((hS x).comp continuous_subtypeVal) continuous_const) ?_
    intro a
    let g : G := denseSeq Z a
    have hh : ⟪x,x - S.T g x⟫ ≤ 0 := by
      have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have ht := hl.const_mul (‖x‖ ^ 2)
      rw [mul_zero] at ht
      exact ge_of_tendsto ht (Eventually.of_forall fun b => estimate S x h (n,a,b) ih)
    have he : x - S.T g x = 0 := by
      apply norm_eq_zero.mp
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at hh
      have he := norm_sub_sq_real x (S.T g x)
      rw [S.norm] at he
      nlinarith
    exact (sub_eq_zero.mp he).symm

theorem residual [Group.IsNilpotent G] (hS : ∀ x : E, Continuous fun g => S.T g x)
    {x : E} (h : ∀ i, x ∈ (R S i).W) : x ∈ (Space.fixed S ⊤).W := by
  simpa only [upperCentralSeries_nilpotencyClass] using
    central_fix S hS h (Group.nilpotencyClass G)

end Tower

end QINilpotent.PaperI.Cuts
