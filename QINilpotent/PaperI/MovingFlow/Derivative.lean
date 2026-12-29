module

public import QINilpotent.PaperI.MovingFlow.Laws
public import QINilpotent.PaperII.Automorphisms.Exponential

/-! The generator of the interpolated powers exponentiates back to the original unipotent operator. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Newton
open Module Set
open Algebra Polynomial

open PaperII.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Module.End ℝ E} {m : ℕ}

theorem path_deriv_zero (N : Module.End ℝ E) (m : ℕ) (x : E) :
    HasDerivAt (fun t => path N m t x) (logarithm N m x) 0 := by
  simp only [path,logarithm,truncation,LinearMap.sum_apply,LinearMap.smul_apply]
  apply HasDerivAt.fun_sum
  intro i _
  exact (((descPochhammer ℝ i).hasDerivAt 0).const_mul ((i.factorial : ℝ)⁻¹)).smul_const _

theorem path_deriv (hn : N^m = 0) (x : E) (t : ℝ) :
    HasDerivAt (fun s => path N m s x) (logarithm N m (path N m t x)) t := by
  have ht : HasDerivAt (fun s => path N m (s+t) x) (logarithm N m (path N m t x)) (t-t) := by
    simp_rw [path_add hn,sub_self]
    exact path_deriv_zero N m _
  simpa only [sub_add_cancel] using ht.comp_sub_const t t

variable [FiniteDimensional ℝ E]

theorem flow_solution (A : E →L[ℝ] E) (f : ℝ → E)
    (h : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) : flow A t (f 0) = f t := by
  have der (s : ℝ) : HasDerivAt (fun r => flow A (-r) (f r)) 0 s := by
    have d := (flow_reverse A s).clm_apply (h s)
    change HasDerivAt _ (-(flow A (-s) (A (f s))) + flow A (-s) (A (f s))) _ at d
    rwa [neg_add_cancel] at d
  have eq := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) 0 t
  simp only [neg_zero,flow_zero,ContinuousLinearMap.id_apply] at eq
  rw [eq,flow_inverse]

theorem flow_logarithm (hn : N^m = 0) (x : E) :
    flow (LinearMap.toContinuousLinearMap (logarithm N m)) 1 x = x + N x := by
  simpa only [path_zero hn,path_one hn,LinearMap.add_apply,one_apply_eq_self] using
    flow_solution (LinearMap.toContinuousLinearMap (logarithm N m)) (fun t => path N m t x)
      (path_deriv hn x) 1

end QINilpotent.PaperI.Moving.Newton
