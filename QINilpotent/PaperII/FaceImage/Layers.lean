module

public import QINilpotent.PaperII.FaceImage.Weights
public import QINilpotent.PaperII.SerreLayers.Principle

/-! Induction on the positive part of the presentation identifies its image with the actual iterated brackets. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

open Serre LieAlgebra LieAlgebra.SemiDirectSum RealLayers
variable {ι L : Type*} [DecidableEq ι] [LieRing L] [LieAlgebra ℝ L]
    {A : Serre.Datum (Option ι)} {x : L} {R : ι → LieDerivation ℝ L L}
    {E : Submodule ℝ L} {a b : ℤ} {p q : Positive ℝ A}
    (t : Serre.Placement A x R)
include t

theorem projected_step (k : 0 < a) (m : p ∈ layer ℝ A none a) (j : ι) :
    t.project ⁅gen ℝ A (some j),p⁆ = R j (t.project p) := by
  change projl _ (t.hom ⁅gen ℝ A (some j),p⁆) = _
  rw [LieHom.map_lie,t.simple,t.lifted (layer_le k m),right_left,projl_inl_apply]
  rfl

theorem projected_lie (k : 0 < a) (l : 0 < b) (m : p ∈ layer ℝ A none a)
    (n : q ∈ layer ℝ A none b) : t.project ⁅p,q⁆ = ⁅t.project p,t.project q⁆ := by
  change projl _ (t.hom ⁅p,q⁆) = _
  rw [LieHom.map_lie,t.lifted (layer_le k m),t.lifted (layer_le l n),
    ← LieHom.map_lie,projl_inl_apply]

theorem image_in_words (h : x ∈ E) (s : ∀ j, ∀ z ∈ E, R j z ∈ E) (n : ℕ) :
    t.image (n+1 : ℤ) ≤ words E n := by
  rintro _ ⟨p,m,rfl⟩
  let P (a : ℤ) (p : Positive ℝ A) := t.project p ∈ words E (a-1).toNat
  have v : P (n+1) p := by
    refine layer_induction P ?_ ?_ ?_ ?_ ?_ ?_ (by omega) m
    · change projl _ (t.hom (gen ℝ A none)) ∈ E
      rw [t.extra,projl_inl_apply]
      exact h
    · intro a
      unfold P
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro a p q u v
      unfold P
      rw [map_add]
      exact Submodule.add_mem _ u v
    · intro a r p u
      unfold P
      rw [map_smul]
      exact Submodule.smul_mem _ r u
    · rintro a k ⟨_|j,w⟩ p m u
      · exact (w rfl).elim
      unfold P
      rw [projected_step t k m]
      exact stable_words (R j).toLinearMap (s j) _ (fun x y => ((R j).apply_lie_eq_add x y).trans
        (add_comm _ _)) _ u
    intro a b k l p m q g u v
    unfold P
    rw [projected_lie t k l m g,show (a+b-1).toNat = (a-1).toNat + (b-1).toNat + 1 by omega]
    exact RealLayers.bracket u v
  simpa only [P,add_sub_cancel_right,Int.toNat_natCast] using v

theorem words_in_image (h : E ≤ t.image 1) (n : ℕ) : words E n ≤ t.image (n+1 : ℤ) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [words,Nat.cast_succ,add_comm _ (1:ℤ)]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,u,y,v,rfl⟩
    exact t.bracket one_pos (by omega) (h u) (ih v)

end QINilpotent.PaperII.Higher
