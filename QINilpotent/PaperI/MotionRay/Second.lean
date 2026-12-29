module

public import QINilpotent.PaperI.MotionRay.Diagonal

/-! A physical estimate for the second displacement, with no bound assumed on compact segments. -/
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

include zero in
theorem displacement (ha : 0 < a) (ha' : a ≤ 1) :
    FieldCost μ (1+a) (fun t => m.k (e.exp (t • X))) := by
  have he := Whole.join (u.large_error hv kill zero gain).cost
    (u.small_error.raise (show (-2:ℝ) ≤ -(1+a) by linarith)).cost
  refine ⟨fun _ => m.second_all _,u.start.propagate (by linarith) he ?_⟩
  intro t _ p hp ht
  simp only [two_mul t,e.line]
  exact m.step (u.mem t) hp ht

omit hv kill gain in
theorem quadratic :
    FieldCost μ 2 (fun t => m.k (e.exp (t • X))) ∧
    FieldCost μ 2 (fun t => m.cross (e.exp (t • X)) (e.exp (t • X))) := by
  have hk : ∀ x ∈ (⊥ : Submodule ℝ U), ∀ y ∈ (⊤ : Submodule ℝ U), B x y = 0 := by simp
  have hz : ∀ x ∈ (⊥ : Submodule ℝ U), ∀ y ∈ (⊥ : Submodule ℝ U), B x y = 0 := by simp
  have hm : v ∈ (⊤ : Submodule ℝ U) := Submodule.mem_top
  exact ⟨(u.displacement hm hk hz u.first_cost zero_lt_one le_rfl).raise (by norm_num),
    (u.diagonal hm hk u.first_cost).raise (by norm_num)⟩

end Along
end Motion

end QINilpotent.PaperI.Scaling
