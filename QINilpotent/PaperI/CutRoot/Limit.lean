module

public import QINilpotent.PaperI.CutRoot.Iteration

/-! The limit is symmetric and commutes with every symmetry of the input. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
namespace Root
variable {A : E →L[ℝ] E}

theorem step_star (hs : IsSelfAdjoint A) (n : ℕ) :
    star (step A n) = step A n := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    rw [step, star_smul, star_trivial, star_add, star_mul, ih, hs.star_eq]

omit [CompleteSpace E] in
theorem step_comm {B : E →L[ℝ] E} (h : Commute B A) (n : ℕ) :
    Commute B (step A n) := by
  induction n with
  | zero => rw [step]; exact Commute.zero_right _
  | succ n ih =>
    rw [step]
    exact (h.add_right (ih.mul_right ih)).smul_right _

theorem limit (hA : ‖A‖ ≤ 1) (hs : IsSelfAdjoint A) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ 1 ∧ IsSelfAdjoint B ∧
      (∀ U, Commute U A → Commute U B) ∧ B + B = A + B * B := by
  obtain ⟨B,h⟩ := cauchySeq_tendsto_of_complete (cauchy hA)
  refine ⟨B, le_of_tendsto_of_tendsto h.norm converges (Eventually.of_forall (bound hA)),
    ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique h.star (by simpa only [step_star hs] using h :
      Tendsto (fun n => star (step A n)) atTop (𝓝 B))
  · intro U hu
    exact tendsto_nhds_unique ((tendsto_const_nhds (x := U)).mul h)
      ((h.mul_const U).congr' (Eventually.of_forall fun n => (step_comm hu n).eq.symm))
  · have hh := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 h)
      (show Tendsto (fun n => step A (n+1)) atTop (𝓝 ((1/2 : ℝ) • (A + B*B))) from
        ((h.mul h).const_add A).const_smul _)
    calc
      B + B = (2 : ℝ) • B := (two_smul ℝ B).symm
      _ = A + B*B := by
        conv_lhs => rw [hh]
        rw [smul_smul]
        norm_num

end Root

end QINilpotent.PaperI.Cuts
