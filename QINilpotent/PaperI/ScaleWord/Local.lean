module

public import QINilpotent.PaperI.ScaleWord.Regular

/-! A common local word chart for nearby fibres. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem local_word : ∃ f, P.Word f ∧ ∃ η : ℝ × L → L, ∀ᶠ p in 𝓝 (0 : ℝ × L),
    ContinuousAt η p ∧ f (p.1,η p) = p.2 := by
  obtain ⟨f,w,z,d⟩ := P.realises_id
  have der := w.lift_regular z d
  let a := der.toOpenPartialHomeomorph (liftWord f)
  have he : a 0 = 0 := Prod.ext rfl (z 0)
  have h0 : 0 ∈ a.target := he ▸ a.map_source der.mem_toOpenPartialHomeomorph_source
  refine ⟨f,w,fun p => (a.symm p).2,?_⟩
  filter_upwards [a.open_target.mem_nhds h0] with p hp
  have eq : liftWord f (a.symm p) = p := a.right_inv hp
  have ht := congrArg Prod.fst eq
  change (a.symm p).1 = p.1 at ht
  refine ⟨(a.symm.continuousAt hp).snd,?_⟩
  rw [← ht]
  exact congrArg Prod.snd eq

theorem Word.repeat_nat {P : Split C} {f : ℝ × L → L} (h : P.Word f) (n : ℕ) :
    P.Word (fun p => (n : ℝ) • f p) := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_smul]; exact P.word_zero
  | succ n ih =>
    have eq (p : ℝ × L) : ((n+1 : ℕ) : ℝ) • f p = P.prod p.1 ((n : ℝ) • f p) (f p) := by
      simpa only [Nat.cast_succ,one_smul] using (P.line p.1 (f p) n 1).symm
    simp only [eq]
    exact ih.join h

end Split

end QINilpotent.PaperI.Scaling
