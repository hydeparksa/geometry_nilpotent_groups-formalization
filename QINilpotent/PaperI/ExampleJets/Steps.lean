module

public import QINilpotent.PaperI.ExampleJets.Iteration

/-! Induction on the jet order now gives summability of every difference. The limiting frame is smooth and bounded to every order. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal


namespace Iteration
variable {Ω : Type} (P : Iteration Ω)

theorem responses (m : ℕ) : ∃ a : ℝ, 1 ≤ a ∧ ∀ o i, Jets m a (P.response o i) := by
  induction m with
  | zero =>
    obtain ⟨a,ha,j⟩ := P.jets 0
    exact ⟨a,ha,fun o i g => j o i _⟩
  | succ m ih =>
    obtain ⟨a,ha,j⟩ := P.jets (m+1)
    obtain ⟨b,hb,k⟩ := ih
    obtain ⟨c,hc,d⟩ := P.propagate hb k
    refine ⟨_,?_,fun o i => Jets.comp (P.frame o i) (P.smooth o i) (j o i) (d o i) hc⟩
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hc)) ha

theorem bounds (m : ℕ) : ∃ b : ℝ, 1 ≤ b ∧ ∀ o i, Jets m b (P.B o i) := by
  obtain ⟨a,ha,h⟩ := P.responses m
  exact P.propagate ha h

theorem regular (o : Ω) : Regular (P.B o) := by
  refine ⟨fun i => (P.frame o i).field,fun m => ?_⟩
  obtain ⟨a,_,h⟩ := P.responses m
  obtain ⟨b,_,j⟩ := P.bounds m
  refine ⟨_,P.sum.mul_right (2^m * a * b),fun i => ?_⟩
  have hf := P.field o i
  have hg := (P.frame o i).field
  have hc := (hf.bilinear hg (ContinuousLinearMap.compL ℝ V V V))
  have hd := ((h o i).bilinear hf hg (j o i) contracted).smul hc (P.t i)
  rw [abs_of_nonneg (P.pos i)] at hd
  simp only [P.step,add_sub_cancel_left]
  exact hd

noncomputable def limit (o : Ω) := (P.regular o).converges.choose

theorem tends (o : Ω) : TendstoUniformly (P.B o) (P.limit o) atTop :=
  (P.regular o).converges.choose_spec

theorem smooth_limit (o : Ω) : Field (P.limit o) :=
  (P.regular o).smooth (P.tends o)

theorem jets_limit (m : ℕ) : ∃ b : ℝ, 1 ≤ b ∧ ∀ o, Jets m b (P.limit o) := by
  obtain ⟨b,hb,h⟩ := P.bounds m
  exact ⟨b,hb,fun o => (P.regular o).jets (P.tends o) (h o)⟩

end Iteration


end QINilpotent.PaperI.Examples.Heis
