module

public import QINilpotent.PaperI.CutIntegral.Segment

/-! The integrated increment of any weakly closed form is a one-cocycle. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Scalar
variable [FiniteDimensional ℝ L] {α : L →ₗ[ℝ] E}
variable [CompleteSpace E] {c : ℕ} (C : CentralFiltration e c) (hS : S.Strong) (h : Closed S e α)
include C hS h

theorem increments {u : E} (hu : S.Smooth e u) :
    ∃ f : G → ℝ, ∀ g k, ⟪S.T g (integral e S α k),u⟫ = f (g*k) - f g := by
  obtain ⟨f,hf⟩ := exists_potential C (smooth_test hu) (frame_closed C.smooth h hu)
  refine ⟨f,fun g k => ?_⟩
  obtain ⟨a,rfl⟩ := e.exp.surjective k
  let ℓ := (innerSL ℝ u).comp (S.T g)
  have hc : Continuous (segment e S α a) := segment_cont hS a
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (g * e.exp (s • a)))
      (ℓ (segment e S α a t)) t := by
    have hh := hf g a t
    rw [evaluate,S.adj (g * e.exp (t • a))⁻¹, inv_inv, S.mul,
      real_inner_comm u (S.T g _)] at hh
    exact hh
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((ℓ.continuous.comp hc).intervalIntegrable 0 1)
  rw [ℓ.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),one_smul,zero_smul,e.zero,
    mul_one] at he
  rw [integral,e.exp.symm_apply_apply,real_inner_comm]
  exact he

theorem cocycle (g k : G) : integral e S α (g*k) =
    integral e S α g + S.T g (integral e S α k) := by
  apply Action.separate hS C.smooth
  intro u hu
  obtain ⟨f,hf⟩ := increments C hS h hu
  have hp (x : G) : ⟪integral e S α x,u⟫ = f x - f 1 := by
    simpa only [one_mul,S.one] using hf 1 x
  rw [hp,inner_add_left,hp,hf]
  abel

end Scalar

end QINilpotent.PaperI.Cuts
