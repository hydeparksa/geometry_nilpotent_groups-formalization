module

public import QINilpotent.PaperI.CutSpaces.Intersection

/-! Strong convergence of the projections onto the removed summands. -/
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

theorem energy (x : E) {i j : ℕ} (h : i ≤ j) :
    dist ((R S i).P x) ((R S j).P x) ^ 2 =
      ‖(R S i).P x‖ ^ 2 - ‖(R S j).P x‖ ^ 2 := by
  let y := (R S j).P x
  have he : ⟪(R S i).P x, y⟫ = ‖y‖ ^ 2 := by
    rw [Space.symm, Space.eq _ (anti S h ((R S j).mem x))]
    have hh := (R S j).symm x y
    rw [(R S j).eq ((R S j).mem x)] at hh
    exact hh.symm.trans (real_inner_self_eq_norm_sq _)
  rw [dist_eq_norm, norm_sub_sq_real, he]
  unfold y
  ring

theorem cauchy (x : E) : CauchySeq (fun i => (R S i).P x) := by
  let f (i : ℕ) := ‖(R S i).P x‖ ^ 2
  have ha : Antitone f := by
    intro i j h
    exact sub_nonneg.mp ((energy S x h) ▸ (sq_nonneg _))
  have hb : BddBelow (range f) := ⟨0,forall_mem_range.mpr fun _ => sq_nonneg _⟩
  apply cauchySeq_of_le_tendsto_0' (fun n => √(f n - ⨅ m, f m))
  · intro n m h
    apply Real.le_sqrt_of_sq_le
    rw [energy S x h]
    exact sub_le_sub_left (ciInf_le hb m) _
  · simpa using ((tendsto_atTop_ciInf ha hb).sub_const (⨅ m, f m)).sqrt

theorem strong [Group.IsNilpotent G] (hS : ∀ x : E, Continuous fun g => S.T g x) (x : E) :
    Tendsto (fun i => (R S i).P x) atTop (𝓝 ((Space.fixed S ⊤).P x)) := by
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchy S x)
  have he : (Space.fixed S ⊤).P x = y := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact residual S hS fun i => (R S i).closed.mem_of_tendsto hy <|
        (eventually_ge_atTop i).mono fun j hj => anti S hj ((R S j).mem x)
    · apply (Space.fixed S ⊤).W.isClosed_orthogonal.mem_of_tendsto (hy.const_sub x)
      exact Eventually.of_forall fun i => Submodule.orthogonal_le (fixed_le S i) ((R S i).rest x)
  rwa [he]

theorem strong_cut [Group.IsNilpotent G] (hS : ∀ x : E, Continuous fun g => S.T g x) (x : E) :
    Tendsto (fun i => (R S i).perp.P x) atTop (𝓝 (x - (Space.fixed S ⊤).P x)) := by
  simpa only [Space.proj_perp] using (strong S hS x).const_sub x

end Tower

end QINilpotent.PaperI.Cuts
