module

public import QINilpotent.PaperI.BoxGap.Line

/-! The Pansu block and its inverse preserve the entire upper flag and the common kernel. -/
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

omit [Fintype ι] in
theorem block_iso (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (h : blockAt H.horizontal B o A.toLinearMap) : FlagIso f A := by
  obtain ⟨_,u,hu⟩ := H.block_equiv hf hi h
  have law : ∀ x y z, H.tensor.T (A x) (A y) (A z) = u (H.tensor.T x y z) := hu
  have inv (s : ℚ) (x : V) := f.invariant s A (Flag.symmetry_of_pair law) x
  refine ⟨fun s x hx => (inv s x).mpr hx,?_,H.tensor.common_iff A u law⟩
  intro s x hx
  exact (inv s (A.symm x)).mp (by rwa [A.apply_symm_apply])

omit [Fintype ι] in
theorem uniform_block (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B →
      ∀ o (A : V ≃ₗ[ℝ] V), blockAt H.horizontal B o A.toLinearMap →
        ∀ x, ‖A x‖ ≤ C * ‖x‖ := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C,c⟩ := lift_bound H.horizontal
  obtain ⟨M,p⟩ := H.horizontal.proj_lip
  refine ⟨(M:ℝ) * (K * C:ℝ),by positivity,?_⟩
  rintro B hf o A ⟨T,lim,_,lift⟩ x
  have t := (lim.tangent.lip hf).dist_le_mul 1 (H.horizontal.lift x)
  have w := (p.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left t M.coe_nonneg)
  rw [map_one,H.horizontal.one,lift,Horizontal.lift,H.horizontal.proj,dist_zero_left] at w
  rw [mul_assoc,mul_assoc]
  exact w.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c x) K.coe_nonneg) M.coe_nonneg)

end QINilpotent.PaperI.Geometry
