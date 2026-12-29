module

public import QINilpotent.PaperII.Diagram.Independent

/-! Every positive root admits a positive pairing with a
simple root. A non-zero raising at that node decreases the loss. -/
@[expose] public section
namespace QINilpotent.PaperII.Diagram
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

theorem some_pair (c : Chamber G D) (b : β ∈ positive G D) :
    ∃ α ∈ nodes G D, 0 < β (sharp T α) := by
  by_contra! h
  have t := by_sums c (P := fun γ => β (sharp T γ) ≤ 0) h
    (fun δ γ u v => by rw [map_add,map_add]; exact add_nonpos u v) b
  exact (sharp_pos (ne_of_positive b)).not_ge t

theorem raise_ne (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-β)) (n : X ≠ 0) (k : Y ≠ 0) (d : 0 < β (sharp T α)) :
    br (X†) Y ≠ 0 := by
  intro z
  have e := mult_norm c a b
  rw [z,map_zero,sub_zero,neg_mul,neg_mul] at e
  exact (mul_pos (mul_pos d (frob_pos n)) (frob_pos k)).not_ge
    (neg_nonneg.mp (e ▸ frob_nonneg _))

theorem raised (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-β)) : br (X†) Y ∈ rootSpace G T (-(β-α)) := by
  rw [neg_sub,sub_eq_add_neg]
  have t := root_bracket c.closed (c.torus.adj_root c.closed c.polar a) b
  rwa [neg_neg] at t

theorem smaller (c : Chamber G D) (a : α ∈ nodes G D) (b : β ∈ positive G D)
    (n : α ≠ β) (m : X ∈ rootSpace G T (-(β-α))) (k : X ≠ 0) :
    β - α ∈ positive G D ∧ (β - α) D < β D := by
  refine ⟨⟨?_,mem_adjointWeights.mpr ⟨_,m,k⟩⟩,by
    rw [LinearMap.sub_apply]; exact sub_lt_self _ a.1.1⟩
  rcases (c.regular.nonzero (neg_ne_zero.mpr (sub_ne_zero.mpr n.symm)) m k).lt_or_gt with l|l
  · rwa [LinearMap.neg_apply,neg_lt_zero] at l
  have w : -(β - α) ∈ positive G D := ⟨l,mem_adjointWeights.mpr
    ⟨_,c.torus.adj_root c.closed c.polar m,fun e =>
      k (ContinuousLinearMap.adjoint.injective (e.trans (map_zero _).symm))⟩⟩
  exact (a.2 _ b _ w (by rw [neg_sub,add_sub_cancel])).elim

end QINilpotent.PaperII.Diagram
