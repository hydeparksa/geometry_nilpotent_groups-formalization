module

public import QINilpotent.PaperII.Parabolic.Activity
public import QINilpotent.PaperII.Retract.Contraction

/-! Infinitesimal decompositions at a possibly singular
exposing direction. The stabiliser contains every non-negative space. -/
@[expose] public section
namespace QINilpotent.PaperII.Chart
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

def stabiliser (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) := alg G ⊓ preserving E

theorem kills (f : Exposes H r S) (a : X ∈ rootSpace G T α) (p : 0 < α H)
    (m : x ∈ faceSpace S) : X x = 0 := by
  refine face_induction (motive := fun y => X y = 0) m ?_ (map_zero X)
    (fun _ _ h k => by rw [map_add,h,k,zero_add])
  intro ν b y h
  by_contra n
  have t := f.bound _ (mem_weights.mpr ⟨_,root_shift a h,n⟩)
  rw [LinearMap.add_apply,(f.on_face _ (f.subset b)).mp b] at t
  exact (lt_add_of_pos_right _ p).not_ge t

theorem nonnegative (t : Torus G T) (f : Exposes H r S)
    (a : X ∈ rootSpace G T α) (p : 0 ≤ α H) : X ∈ stabiliser G (faceSpace S) := by
  refine ⟨a.1,fun x m => ?_⟩
  rcases p.eq_or_lt with q|q
  · have u := DFunLike.congr_fun (a.2 H) x
    rw [← q,zero_smul] at u
    change H.val (X x) - X (H.val x) = 0 at u
    rw [f.eigen m,map_smul] at u
    exact (f.full_eigenspace t).mpr (sub_eq_zero.mp u)
  rw [kills f a q m]
  exact Submodule.zero_mem _

theorem lowering_sum (t : Torus G T) (hg : ClosedGroup G) (f : Exposes H r S) :
    lowering G H ⊔ stabiliser G (faceSpace S) = alg G := by
  refine le_antisymm (sup_le (raising_le _ _) inf_le_left) ?_
  rw [← t.root_sum hg]
  refine iSup_le fun α X m => ?_
  rcases lt_or_ge (α H) 0 with p|p
  · exact Submodule.mem_sup_left (mem_lowering p m)
  exact Submodule.mem_sup_right (nonnegative t f m p)

theorem compact_sum (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (f : Exposes H r S) : alg (K G) ⊔ stabiliser G (faceSpace S) = alg G := by
  refine le_antisymm (sup_le (fun _ m => (hg.skew_iff.mp m).1) inf_le_left) ?_
  rw [← t.root_sum hg]
  refine iSup_le fun α X m => ?_
  rcases le_or_gt 0 (α H) with a|a
  · exact Submodule.mem_sup_right (nonnegative t f m a)
  have v := nonnegative t f (t.adj_root hg p m)
    (by rw [LinearMap.neg_apply]; exact (neg_pos.mpr a).le)
  exact Submodule.mem_sup.mpr ⟨X-X†,hg.skew_iff.mpr ⟨(alg G).sub_mem m.1 v.1,skew_axis X⟩,
    X†,v,sub_add_cancel _ _⟩

end QINilpotent.PaperII.Chart
