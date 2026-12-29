module

public import QINilpotent.PaperI.BoxModel.Cosets

/-! The power estimate needs only the two conclusions of le:qual on the lifted map. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open MeasureTheory.Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable [IsIsometricSMul G G] {ι : Type*} [Fintype ι] (f : Flag.Frame H.tensor ι)
    {A : V ≃ₗ[ℝ] V} {K J : ℝ≥0} {B : G ≃ G} {o : G}
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (S : Stratified d D' j m)
    {π : N →* G} (h : Flow.Graded e i d j π LinearMap.id)
attribute [local instance] Horizontal.normal_I

include h in
theorem pullback_model (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (ho : B 1 = 1)
    (hb : blockAt H.horizontal B o A.toLinearMap) {C : ℝ} (hc : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    {F : N → V} (he : ∀ w, H.horizontal.p (B (π w)) = F w) :
    Model f S.horizontal C F A := by
  obtain ⟨top,fac⟩ := Cones.le_qual H f hf hi ho hb
  rw [← Cones.aboveHalf_eq] at fac
  obtain ⟨g,hg⟩ := fac
  have eq (x y : G) (hxy : (x : G ⧸ H.horizontal.I (Cones.aboveHalf f)) = y) :
      clean f (H.horizontal.p (B x) - A (H.horizontal.p x)) =
        clean f (H.horizontal.p (B y) - A (H.horizontal.p y)) := by
    have hg' := (hg x).trans ((congrArg g hxy).trans (hg y).symm)
    rw [← sub_eq_zero,← map_sub,clean_iff]
    exact (Submodule.Quotient.eq _).mp hg'
  have proj (w : N) : H.horizontal.p (π w) = S.horizontal.p w := h.horizontal H S w
  refine ⟨block_iso H f hf hi hb,hc,?_,?_,?_⟩
  · intro w
    rw [← he,← proj]
    exact top _
  · intro x hx
    have ex := eq (H.horizontal.lift x) 1
      (by rw [QuotientGroup.mk_one]; exact (QuotientGroup.eq_one_iff _).mpr (lifted_top H f hx))
    have l : π (S.horizontal.lift x) = H.horizontal.lift x := h.lift _
    rw [ho,H.horizontal.one,map_zero,sub_zero,map_zero,Horizontal.lift,H.horizontal.proj,
      map_sub,sub_eq_zero] at ex
    rw [← he,l]
    exact ex
  · intro T t _ act w
    rw [← he,← he,← proj,← proj]
    exact eq _ _ (stretch_class H f S h T t act w)

end QINilpotent.PaperI.Geometry
