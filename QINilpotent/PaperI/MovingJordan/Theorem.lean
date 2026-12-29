module

public import QINilpotent.PaperI.MovingJordan.Bilinear

/-! If an automorphism induces a unipotent action, its unipotent part induces the same action and still preserves the bilinear law. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Jordan
open Module Set
open Algebra Polynomial

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A S : Module.End ℝ E} {B T : Module.End ℝ F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem unipotent_lift (β : Bilin E) (p : E →ₗ[ℝ] F) {D : Module.End ℝ F}
    (nil : IsNilpotent D) (A : Module.End ℝ E) (inj : Function.Injective A)
    (h : ∀ x y, β (A x) (A y) = A (β x y))
    (mark : ∀ x, p (A x) = p x + D (p x)) :
    ∃ N : Module.End ℝ E, IsNilpotent N ∧
      (∀ x y, β ((1+N) x) ((1+N) y) = (1+N) (β x y)) ∧ ∀ x, p (N x) = D (p x) := by
  obtain ⟨S,hs⟩ := Part.exists_part A
  have si := hs.injective inj
  let U := LinearEquiv.ofBijective S ⟨si,LinearMap.injective_iff_surjective.mp si⟩
  let T := U.symm.toLinearMap
  have st (x : E) : S (T x) = x := U.apply_symm_apply x
  have ts (x : E) : T (S x) = x := U.symm_apply_apply x
  have ta : Commute T A := by
    show T*A = A*T
    ext x
    apply si
    rw [mul_apply_eq_comp,mul_apply_eq_comp,st,← show A (S (T x)) = S (A (T x)) from
      LinearMap.congr_fun hs.comm.eq _,st]
  have tc : Commute T S := by
    show T*S = S*T
    ext x
    exact (ts x).trans (st x).symm
  have hu : Part (1+D) 1 := Part.unipotent (by rwa [add_sub_cancel_left])
  have eq (x : E) : p (S x) = p x := hs.intertwine hu p mark x
  let N := T * (A-S)
  have link (x : E) : S (N x) = A x - S x := st _
  have full (x : E) : S ((1+N) x) = A x := by
    rw [LinearMap.add_apply,one_apply_eq_self,map_add,link,add_sub_cancel]
  refine ⟨N,(ta.sub_right tc).isNilpotent_mul_left hs.nil,fun x y => ?_,fun x => ?_⟩
  · apply si
    rw [← hs.respects β h,full,full,full,h]
  · rw [← eq,link,map_sub,mark,eq,add_sub_cancel_left]

end QINilpotent.PaperI.Moving.Jordan
