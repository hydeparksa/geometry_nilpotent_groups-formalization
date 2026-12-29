module

public import QINilpotent.PaperI.Generation

/-! The associated graded map is completely determined by its degree-one component, without any choice of sections. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open LieModule Module

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem first_bracket {x y : L} {n : ℕ} (h : x ∈ layer L 1) (k : y ∈ layer L n) :
    ⁅x,y⁆ ∈ layer L (n+2) := by
  change x ∈ (layer L 1).toSubmodule at h
  rw [layer,lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span'] at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,_,b,_,rfl⟩ := hz
    rw [lie_lie,layer,lowerCentralSeries_succ,lowerCentralSeries_succ]
    exact sub_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a)
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) k))
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b)
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) k))
  | zero => rw [zero_lie]; exact LieSubmodule.zero_mem _
  | add x z _ _ a b => rw [add_lie]; exact add_mem a b
  | smul a x _ b => rw [smul_lie]; exact (layer L (n+2)).toSubmodule.smul_mem a b

theorem graded_unique (f g : L →ₗ⁅ℝ⁆ M) (first : ∀ x, f x - g x ∈ layer M 1) :
    ∀ n : ℕ, ∀ x ∈ layer L n, f x - g x ∈ layer M (n+1) := by
  intro n
  induction n with
  | zero => exact fun x _ => first x
  | succ n ih =>
    change (layer L (n+1)).toSubmodule ≤ (layer M (n+2)).toSubmodule.comap
      (f.toLinearMap - g.toLinearMap)
    rw [layer,lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,_,y,hy,rfl⟩
    change f ⁅x,y⁆ - g ⁅x,y⁆ ∈ layer M (n+2)
    have h : f y ∈ layer M n := LieIdeal.map_lowerCentralSeries_le (f := f) n (LieIdeal.mem_map hy)
    rw [f.map_lie,g.map_lie,← sub_add_sub_cancel _ ⁅g x,f y⁆,← sub_lie,← lie_sub]
    refine add_mem (first_bracket (first x) h) ?_
    rw [layer,lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih y hy)

end QINilpotent.PaperI.Main
