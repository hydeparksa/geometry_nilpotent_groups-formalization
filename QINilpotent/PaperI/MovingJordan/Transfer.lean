module

public import QINilpotent.PaperI.MovingJordan.Composition

/-! Semisimplicity passes to both composition actions by the square-free polynomial criterion. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Jordan
open Module Set
open Algebra Polynomial

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {A S : Module.End ℝ E} {B T : Module.End ℝ F}

theorem pre_comm (F : Type*) [AddCommGroup F] [Module ℝ F] (h : Commute A S) :
    Commute (pre F A) (pre F S) := by
  show pre F A * pre F S = pre F S * pre F A
  ext f x
  exact congrArg f (LinearMap.congr_fun h.eq.symm x)

theorem post_comm (E : Type*) [AddCommGroup E] [Module ℝ E] (h : Commute B T) :
    Commute (post E B) (post E T) := by
  show post E B * post E T = post E T * post E B
  ext f x
  exact LinearMap.congr_fun h.eq (f x)

theorem Part.precomp (F : Type*) [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] (h : Part A S) : Part (pre F A) (pre F S) := by
  refine ⟨pre_comm F h.comm,?_,?_⟩
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.semisimple.minpoly_squarefree
    ext f x
    rw [pre_poly,minpoly.aeval,LinearMap.zero_apply,map_zero]
    rfl
  · obtain ⟨n,hn⟩ := h.nil
    have e : pre F A - pre F S = pre F (A-S) := by
      ext f x
      exact (map_sub f _ _).symm
    rw [e]
    refine ⟨n,?_⟩
    ext f x
    rw [pre_pow,hn,LinearMap.zero_apply,map_zero]
    rfl

theorem Part.postcomp (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ F] (h : Part B T) : Part (post E B) (post E T) := by
  refine ⟨post_comm E h.comm,?_,?_⟩
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.semisimple.minpoly_squarefree
    ext f x
    rw [post_poly,minpoly.aeval]
    rfl
  · obtain ⟨n,hn⟩ := h.nil
    rw [show post E B - post E T = post E (B-T) from rfl]
    refine ⟨n,?_⟩
    ext f x
    rw [post_pow,hn]
    rfl

theorem Part.intertwine [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (a : Part A S) (b : Part B T) (p : E →ₗ[ℝ] F) (e : ∀ x, p (A x) = B (p x)) (x : E) :
    p (S x) = T (p x) := by
  have c := (a.precomp F).sub (b.postcomp E) (commute _ _) (commute _ _)
    (commute _ _) (commute _ _)
  have he : (pre F A - post E B) p = 0 := sub_eq_zero.mpr (LinearMap.ext e)
  exact LinearMap.congr_fun (sub_eq_zero.mp (c.zero_on p he)) x

end QINilpotent.PaperI.Moving.Jordan
