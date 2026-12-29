module

public import QINilpotent.PaperI.HorizontalControl.Curves

/-! The first projection determines a based Lipschitz map between two different stratified groups. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

variable {N M W : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {d : ExpChart N M} {j : W →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)

omit [IsIsometricSMul G G] in
theorem map_quotient {F A : G → N} (hf : Along H.horizontal F) (ha : Along H.horizontal A)
    (eq : ∀ x, T.horizontal.p (F x) = T.horizontal.p (A x)) (x : G) :
    F x * (A x)⁻¹ = F 1 * (A 1)⁻¹ := by
  have : LocallyCompactSpace N := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  let q (y : G) := F y * (A y)⁻¹
  have inv (v : V) (y : G) : q (y * H.horizontal.lift v) = q y := by
    obtain ⟨_,u⟩ := hf y v
    obtain ⟨_,w⟩ := ha y v
    simpa only [q,Function.comp_apply,path,one_smul,zero_smul,Horizontal.lift,
      map_zero,e.zero,mul_one] using! T.curve_quotient u w (fun t => eq _) 1
  exact H.generates.constant inv x

include H in
theorem fibre {F : G → N} (hf : LipschitzWith K F) (one : F 1 = 1) (h : G)
    (eq : ∀ x, T.horizontal.p (F (h*x)) = T.horizontal.p (F x)) (x : G) :
    F (h*x) = F h * F x := by
  have hh := map_quotient H T
    (along_lip _ (hf.comp (isometry_mul_left h).lipschitzWith)) (along_lip _ hf) eq x
  simp only [Function.comp_apply,mul_one,one,inv_one] at hh
  exact mul_inv_eq_iff_eq_mul.mp hh

end QINilpotent.PaperI.Geometry
