module

public import QINilpotent.PaperII.LargeWeight.Form

/-! The adjoint weights lie in the interval from minus four to four. Above this interval both pairings vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w z : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

namespace Large
variable (d : Large M Y μ α x J t)
include d

theorem first_weight (h : X ∈ rootSpace M T (-α)) :
    (coroot α).val (X x) = (μ (coroot α) - 2) • X x := by
  rw [apply_br (lower_relation d.ne h),mem_hSpace.mp d.top,map_smul,smul_apply,
    neg_smul,sub_smul,sub_eq_add_neg]

theorem vanish {a b : ℝ} (p : (coroot α).val v = a • v)
    (q : (coroot α).val w = b • w) (l : 4 < a+b) :
    pair J v w = 0 ∧ r M J v w = 0 := by
  constructor
  · have h := d.rev.invariant d.derived_coroot v w
    rw [p,q,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
    apply (mul_eq_zero.mp (show (a+b) * pair J v w = 0 by linarith)).resolve_left
    linarith
  apply d.outside_range ((closed_alg d.closed).ideal.le (d.rev.r_mem _ _)) (s := a+b)
  · rw [d.rev.r_action d.closed d.polar d.derived_coroot,p,q,map_smul,
      LinearMap.smul_apply,map_smul,add_smul]
  exact l.trans_le (le_abs_self _)

theorem vanish_act {a b : ℝ} (p : (coroot α).val v = a • v)
    (q : (coroot α).val w = b • w) (l : 8 < a+b) (m : A ∈ alg M) :
    pair J v (A w) = 0 ∧ r M J v (A w) = 0 := by
  refine d.torus.root_induction d.closed (motive := fun Z =>
    pair J v (Z w) = 0 ∧ r M J v (Z w) = 0) m ?_ (by simp) ?_
  · intro β X h
    by_cases n : X = 0
    · simp [n]
    have e : (coroot α).val (X w) = (b+β (coroot α)) • X w := by
      rw [apply_br (h.2 (coroot α)),q,map_smul,smul_apply,add_smul]
    exact d.vanish p e (by linarith [(abs_le.mp (d.root_range h n)).1])
  intro X Z h k
  rw [add_apply,map_add,map_add,h.1,k.1,h.2,k.2,zero_add,zero_add]
  exact ⟨rfl,rfl⟩

theorem top_weight : (coroot α).val x = μ (coroot α) • x := mem_hSpace.mp d.top _

theorem top_bottom : pair J x (J x) = 1 := by
  rw [pair_apply,d.rev.square,real_inner_self_eq_norm_sq,d.unit,one_pow]

theorem paired_moment : r M J x (J x) = t • (coroot α).val := by
  rw [r_apply,d.rev.square,d.axis]

end Large

end QINilpotent.PaperII.Spherical
