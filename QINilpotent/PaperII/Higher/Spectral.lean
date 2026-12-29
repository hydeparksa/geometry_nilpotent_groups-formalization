module

public import QINilpotent.PaperII.Higher.Signs

/-! Recover the action of an involution from a second operator with integral logarithmic spectrum. -/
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

def joint (A B : L →L[ℝ] L) (x : L) : Prop :=
  ∃ k : ℕ, A x = (-1:ℝ)^k • x ∧ x ∈ eig B (k:ℝ)

noncomputable def signedSpan (A B : L →L[ℝ] L) : Submodule ℝ L :=
  Submodule.span ℝ {x | joint A B x}

theorem joint.inside (a : joint A B x) : x ∈ signedSpan A B := Submodule.subset_span a

theorem signed_even (h : x ∈ signedSpan A B) (v : x ∈ eig B (k:ℝ)) (p : Even k) :
    A x = x := by
  let S := ({(k:ℝ)} : Set ℝ)
  have e : B (A x) = A (B x) := by
    clear v
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,r,s⟩ := hy
      rw [r,map_smul,mem_eig.mp s,map_smul,r,smul_comm]
    | zero => simp
    | add y z _ _ r s => rw [map_add,map_add,map_add,map_add,r,s]
    | smul a y _ r => rw [map_smul,map_smul,map_smul,map_smul,r]
  have u : A x ∈ eig B (k:ℝ) := mem_eig.mpr (by rw [e,mem_eig.mp v,map_smul])
  have f : signedSpan A B ≤ (band B Sᶜ).comap (A.toLinearMap - LinearMap.id) := by
    apply Submodule.span_le.mpr
    intro y w
    change A y - y ∈ band B Sᶜ
    obtain ⟨j,r,s⟩ := w
    by_cases q : j = k
    · subst j
      rw [r,p.neg_one_pow,one_smul,sub_self]
      exact Submodule.zero_mem _
    apply in_band (show (j:ℝ) ∈ Sᶜ by simpa [S])
    rw [r]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ s) s
  apply sub_eq_zero.mp
  exact Submodule.disjoint_def.mp (band_disjoint B (disjoint_compl_right (a := S))) _
    (in_band (mem_singleton (k:ℝ)) (Submodule.sub_mem _ u v)) (f h)

end QINilpotent.PaperII.Higher
