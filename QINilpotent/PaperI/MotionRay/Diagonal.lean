module

public import QINilpotent.PaperI.MotionRay.Error

/-! Along one flow the second error improves as soon as the residual directions pair trivially. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable {m w} {L : Type*} [TopologicalSpace G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {a b : ℝ} {v : U}
namespace Along
variable (u : m.Along e X v) [FiniteDimensional ℝ U]
    {M A : Submodule ℝ U} (hv : v ∈ A)
    (kill : ∀ x ∈ M, ∀ y ∈ A, B x y = 0)
    (zero : ∀ x ∈ M, ∀ y ∈ M, B x y = 0)
    (gain : ModCost μ a M (fun t => m.f (e.exp (t • X))))

include u hv kill gain

theorem diagonal :
    FieldCost μ (1+a) (fun t => m.cross (e.exp (t • X)) (e.exp (t • X))) := by
  have hm : ModCost μ a A (fun t _ => m.a (e.exp (t • X))) := by
    apply ModCost.within
    intro t _
    rw [u.mark]
    exact A.smul_mem t hv
  have h := mixed_estimate B kill u.first_cost u.mark_cost gain hm le_rfl (add_comm _ _).le
  refine h.congr fun t => Eventually.of_forall fun ω => ?_
  have hz : B (m.a (e.exp (t • X))) (m.a (e.exp (t • X))) = 0 := by
    linarith [m.skew (m.a (e.exp (t • X))) (m.a (e.exp (t • X)))]
  simp only [cross,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hz,smul_zero,add_zero]

include zero in
theorem large_error : FieldCost μ (1+a) (fun t => m.defect (e.exp (t • X))) := by
  have hs := fun t : ℝ => T.mp (e.exp (t • X))
  have he := mixed_estimate B zero u.first_cost (u.first_cost.shift hs)
    gain (gain.shift hs) le_rfl (add_comm _ _).le
  exact (u.diagonal hv kill gain).add (he.scale (1/2))

end Along
end Motion

end QINilpotent.PaperI.Scaling
