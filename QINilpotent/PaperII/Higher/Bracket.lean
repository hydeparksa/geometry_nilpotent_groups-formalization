module

public import QINilpotent.PaperII.Higher.Spectral

/-! Brackets add the integer exponents and multiply the two signs. -/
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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    (a : ∀ x y, A (e.ad x y) = e.ad (A x) (A y))
    (b : ∀ x y, B (e.ad x y) = e.ad (B x) (B y))
include a b

theorem joint_ad (u : joint A B x) (v : joint A B y) : joint A B (e.ad x y) := by
  obtain ⟨j,r,s⟩ := u
  obtain ⟨k,t,w⟩ := v
  refine ⟨j+k,?_,?_⟩
  · rw [a,r,t,map_smul e.ad,smul_apply,map_smul,smul_smul,pow_add]
  rw [mem_eig,b,mem_eig.mp s,mem_eig.mp w,map_smul e.ad,smul_apply,map_smul,smul_smul,
    Nat.cast_add,Real.exp_add]

theorem signed_ad (u : x ∈ signedSpan A B) (v : y ∈ signedSpan A B) :
    e.ad x y ∈ signedSpan A B := by
  suffices signedSpan A B ≤ (signedSpan A B).comap (e.ad.flip y).toLinearMap from this u
  refine Submodule.span_le.mpr ?_
  intro x hx
  suffices signedSpan A B ≤ (signedSpan A B).comap (e.ad x).toLinearMap from this v
  exact Submodule.span_le.mpr fun _ hy => (joint_ad a b hx hy).inside

end QINilpotent.PaperII.Higher
