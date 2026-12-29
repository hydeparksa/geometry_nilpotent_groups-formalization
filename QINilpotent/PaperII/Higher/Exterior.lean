module

public import QINilpotent.PaperII.Higher.Spectral

/-! The signed spectral decomposition passes to exterior powers. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

open Cut
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {A B : L →L[ℝ] L} {M : Submodule ℝ L} {x y : L} {n k j : ℕ} {C : Chain L n}

variable [FiniteDimensional ℝ L]

theorem joint_insert (a : joint A B x) (t : joint (action A n) (action B n) C) :
    joint (action A (n+1)) (action B (n+1)) (insertAt n x C) := by
  obtain ⟨j,f,g⟩ := a
  obtain ⟨k,u,v⟩ := t
  refine ⟨j+k,?_,by rw [Nat.cast_add]; exact weight_insert g v⟩
  change pushChain A n C = _ at u
  change pushChain A (n+1) _ = _
  rw [push_insert,f,u,insert_scale,map_smul,smul_smul,pow_add]

theorem signed_chains (t : M ≤ signedSpan A B) (n : ℕ) :
    part M n ≤ signedSpan (L := Chain L n) (action A n) (action B n) := by
  induction n with
  | zero =>
    intro C _
    exact joint.inside ⟨0,by rw [pow_zero,one_smul]; exact fixed_chain.mp (empty_fixed A (show C ∈ (⊤ : Submodule ℝ _) from trivial)),
      by rw [Nat.cast_zero]; exact empty_fixed B (show C ∈ (⊤ : Submodule ℝ _) from trivial)⟩
  | succ n ih =>
    refine part_generate (U := {x | joint A B x}) t ?_
    intro x hx C hC
    exact (show signedSpan (L := Chain L n) (action A n) (action B n) ≤
      (signedSpan (L := Chain L (n+1)) (action A (n+1)) (action B (n+1))).comap (insertAt n x) from
      Submodule.span_le.mpr fun _ h => (joint_insert hx h).inside) (ih hC)

theorem signed_push (t : M ≤ signedSpan A B) (v : C ∈ part M n)
    (w : C ∈ level B n (k:ℝ)) (p : Even k) : pushChain A n C = C :=
  signed_even (signed_chains t _ v) w p

end QINilpotent.PaperII.Higher
