module

public import QINilpotent.PaperI.FibreCover.Hopf

/-! The fibre identity transfers injectivity on the kernel to injectivity on every fibre. -/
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
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {F : G → G} {φ : N ≃ N} (hf : LipschitzWith K F)
    (hi : LipschitzWith J φ.symm) (comm : ∀ x, π (F x) = φ (π x))

include H T h hf hi comm

theorem cover_inj (one : F 1 = 1) : Function.Injective F := by
  have add (a : G) (ha : π a = 1) (x : G) : F (a*x) = F a * F x := by
    refine fibre H H hf one a (fun y => ?_) x
    have hh : π (F (a*y)) = π (F y) := by rw [comm,comm,map_mul,ha,one_mul]
    exact ((h.horizontal T H _).symm.trans (congrArg T.horizontal.p hh)).trans (h.horizontal T H _)
  have he (x : G) : F x ∈ π.ker ↔ x ∈ π.ker := by
    change π (F x) = 1 ↔ π x = 1
    have ho : φ 1 = 1 := by simpa [one] using (comm 1).symm
    rw [comm,← φ.injective.eq_iff (a := π x),ho]
  let R : π.ker →* π.ker := {
    toFun x := ⟨F x,(he x).mpr x.property⟩
    map_one' := Subtype.ext one
    map_mul' x y := Subtype.ext (add x x.property y) }
  have ho : Function.Surjective R := by
    intro x
    obtain ⟨y,hy⟩ := cover_onto H T h hf hi comm one x
    exact ⟨⟨y,(he y).mp (hy.symm ▸ x.property)⟩,Subtype.ext hy⟩
  have hc : Continuous R :=
    (hf.continuous.comp continuous_subtypeVal).subtype_mk _
  have inj := injective_endo ((match_ker e d h.cont).restrict H.smooth) R hc ho
  intro x y heq
  have he' : π x = π y := φ.injective ((comm x).symm.trans ((congrArg π heq).trans (comm y)))
  have hm : π (x*y⁻¹) = 1 := by rw [map_mul,map_inv,he',mul_inv_cancel]
  have hw := add _ hm y
  rw [inv_mul_cancel_right,heq] at hw
  have hk : F (x*y⁻¹) = 1 := mul_right_cancel (hw.symm.trans (one_mul _).symm)
  have he'' : (⟨x*y⁻¹,hm⟩ : π.ker) = 1 := inj (Subtype.ext (hk.trans one.symm))
  exact mul_inv_eq_one.mp (congrArg Subtype.val he'')

end QINilpotent.PaperI.Geometry
