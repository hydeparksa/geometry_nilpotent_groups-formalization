module

public import QINilpotent.PaperI.MotionRay.Propagation

/-! Linear control of the marking and of the first displacement on a flow, including times close to zero. -/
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

structure Along (m : Motion T D B) (e : ExpChart G L) (X : L) (v : U) : Prop where
  mem : ∀ t : ℝ, e.exp (t • X) ∈ D
  mark : ∀ t : ℝ, m.a (e.exp (t • X)) = t • v
  raw : ∀ l : Dual ℝ U, Whole 1 (fun t p => lpNorm (fun ω => l (m.f (e.exp (t • X)) ω)) p μ)
  start : LinearStart (fun t p => lpNorm (m.k (e.exp (t • X))) p μ)

namespace Along
variable (u : m.Along e X v)

include u

theorem marking (l : Dual ℝ U) :
    Whole 1 (fun t p => lpNorm (fun _ : Ω => l (m.a (e.exp (t • X)))) p μ) := by
  refine ⟨_,Allowance.const |l v| (abs_nonneg _),fun t ht p hp _ => ?_⟩
  dsimp only
  rw [lp_const (le_trans (by norm_num) hp),Real.norm_eq_abs,u.mark,map_smul,smul_eq_mul,
    abs_mul,abs_of_pos ht,Real.rpow_one,mul_comm]

theorem mark_cost : RowCost μ 1 (fun t _ => m.a (e.exp (t • X))) :=
  fun l _ => ⟨fun _ => .const _,(u.marking l).cost⟩

theorem mark_inv : RowCost μ (-1) (fun t _ => m.a (e.exp (t⁻¹ • X))) :=
  fun l _ => ⟨fun _ => .const _,(u.marking l).inverse⟩

omit [IsProbabilityMeasure μ] in
theorem first_cost : RowCost μ 1 (fun t => m.f (e.exp (t • X))) :=
  fun l _ => ⟨fun _ => m.first_all _ _,(u.raw l).cost⟩

omit [IsProbabilityMeasure μ] in
theorem first_inv : RowCost μ (-1) (fun t => m.f (e.exp (t⁻¹ • X))) :=
  fun l _ => ⟨fun _ => m.first_all _ _,(u.raw l).inverse⟩

end Along
end Motion

end QINilpotent.PaperI.Scaling
