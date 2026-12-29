module

public import QINilpotent.PaperII.Adapted.Polar

/-! The midpoint inequality for a representation respecting adjoints.
The same inequality applies to the original space and to the
representation containing the line of relations. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

open Variation
open scoped ContDiff

structure Action (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] where
  act : (V →L[ℝ] V) →* (W →L[ℝ] W)
  smooth : ContDiff ℝ ∞ act
  adj : ∀ A, act (A†) = (act A)†

def standard (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Action V V where
  act := MonoidHom.id _
  smooth := contDiff_id
  adj _ := rfl

variable (ρ : Action V W)

theorem Action.cont : Continuous ρ.act := ρ.smooth.continuous

def Action.Line (p : W) (A : V →L[ℝ] V) := ∃ c : ℝ, ρ.act A p = c • p

noncomputable def Action.cost (p : W) (A : V →L[ℝ] V) := ‖ρ.act A p‖

theorem Action.cost_cont (p : W) : Continuous (ρ.cost p) :=
  (ρ.cont.clm_apply continuous_const).norm

theorem Action.mul (A B : V →L[ℝ] V) (x : W) :
    ρ.act (A * B) x = ρ.act A (ρ.act B x) := by rw [map_mul]; rfl

theorem Action.one (x : W) : ρ.act 1 x = x := by rw [map_one]; rfl

theorem Action.midpoint {X : V →L[ℝ] V} (hx : X† = X) (x : W) {s t u : ℝ} (h : u+u = s+t) :
    ‖ρ.act (flow X u) x‖^2 = ⟪ρ.act (flow X s) x, ρ.act (flow X t) x⟫ := by
  have adj (r : ℝ) : (ρ.act (flow X r))† = ρ.act (flow X r) := by
    rw [← ρ.adj,flow_adjoint hx]
  rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right (ρ.act (flow X s)),adj,adj,← ρ.mul,← ρ.mul,
    ← flow_add,← flow_add,h]

theorem Action.convex {X : V →L[ℝ] V} (hx : X† = X) (x : W) {s t u : ℝ} (h : u+u = s+t) :
    ‖ρ.act (flow X u) x‖^2 ≤ ‖ρ.act (flow X s) x‖ * ‖ρ.act (flow X t) x‖ := by
  rw [ρ.midpoint hx x h]
  exact (Real.le_norm_self _).trans (norm_inner_le_norm _ _)

theorem Action.quarter {X B : V →L[ℝ] V} (hx : X† = X) (eq : flow X 1 = B† * B) (x : W) :
    ‖ρ.act (flow X (1/4)) x‖^2 ≤ ‖x‖ * ‖ρ.act B x‖ := by
  have u := ρ.convex hx x (show (1:ℝ)/4 + 1/4 = 0 + 1/2 by norm_num)
  have w := ρ.midpoint hx x (show (1:ℝ)/2 + 1/2 = 0 + 1 by norm_num)
  have z : flow X 0 = 1 := flow_zero _
  rw [z,ρ.one,eq,ρ.mul,ρ.adj,ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq] at w
  rw [z,ρ.one, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp w] at u
  exact u

theorem Action.comparison {A : V →L[ℝ] V} {p : W} {c : ℝ} (ha : Unimodular A)
    (hp : ρ.act A p = c • p) (hc : |c| ≤ 1) : Comparison (ρ.cost p) A := by
  intro g hg
  obtain ⟨a,rfl⟩ := as_operator hg.ne
  let B := operator a * A * operator a⁻¹
  have eq : B * operator a = operator a * A := by
    unfold B
    rw [mul_assoc,inv_op,mul_one]
  have det : B.det = A.det := by
    apply mul_right_cancel₀ (det_op a)
    rw [← det_mul,eq,det_mul,mul_comm]
  obtain ⟨X,hx,h⟩ := polar_log (show B.det ≠ 0 from det.symm ▸ ha.ne)
  have gram : (flow X 1).det = 1 := by rw [h,gram_det,det,show |A.det| = 1 from ha,one_pow]
  let q := flow X (1/4)
  have hq : |q.det| = 1 := flow_unimodular hx gram _
  refine ⟨q * operator a,?_,?_,?_⟩
  · rw [Unimodular,det_mul,abs_mul,hq,one_mul]
    exact hg
  · have u := ρ.quarter hx h (ρ.act (operator a) p)
    rw [← ρ.mul B,eq,ρ.mul,hp,map_smul,norm_smul,Real.norm_eq_abs] at u
    rw [Action.cost,Action.cost,ρ.mul]
    exact le_of_sq_le_sq (u.trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc)
        (norm_nonneg _))) (norm_nonneg _)
  · intro x
    have d := (standard V).quarter hx h (operator a x)
    change ‖q (operator a x)‖^2 ≤ _ * ‖(B * operator a) x‖ at d
    rw [eq] at d
    exact d

end QINilpotent.PaperII.Adapted
