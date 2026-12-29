module

public import QINilpotent.PaperII.Compact.Central

/-! The lifted action of the orthogonal subgroup preserves unsigned
volume by compactness. This holds for the full Lie algebra in any
choice of norm. -/
@[expose] public section
namespace QINilpotent.PaperII.CompactCase
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Centre
open scoped RealInnerProductSpace InnerProduct ContDiff

open Retract Homology
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {b : V ≃ₗ[ℝ] V} {s : ℝ} {X Y : V →L[ℝ] V}

omit [FiniteDimensional ℝ L] in
theorem full_mul (A B : L →L[ℝ] L) : (A*B).det = A.det*B.det := LinearMap.det_comp _ _

omit [FiniteDimensional ℝ L] in
theorem full_one : (1 : L →L[ℝ] L).det = 1 := LinearMap.det_id

theorem compact_det_le (H : Stratified e D i c)
    (u : X ∈ operators (K (fullGroup H.horizontal))) : |(extend H X).det| ≤ 1 := by
  let S := operators (K (fullGroup H.horizontal))
  have one : (1 : V →L[ℝ] V) ∈ S := mem_operators.mpr (one_mem _)
  obtain ⟨Y,y,k⟩ := (closed_full H).compact.exists_isMaxOn ⟨1,one⟩
    ((ContinuousLinearMap.continuous_det.comp (extend_cont H)).abs.continuousOn)
  have f : |(extend H 1).det| ≤ |(extend H Y).det| := k one
  rw [extend_one,full_one,abs_one] at f
  have t : |(extend H (X*Y)).det| ≤ |(extend H Y).det| := k (operators_mul u y)
  rw [extend_mul H (mem_K.mp u).1 (mem_K.mp y).1,full_mul,abs_mul] at t
  exact le_of_mul_le_mul_right (t.trans_eq (one_mul _).symm) (by linarith)

theorem compact_det (H : Stratified e D i c)
    (u : X ∈ operators (K (fullGroup H.horizontal))) : |(extend H X).det| = 1 := by
  have v := adj_K u
  have d : |(extend H (X†*X)).det| = 1 := by rw [(mem_K.mp u).2,extend_one,full_one,abs_one]
  rw [extend_mul H (mem_K.mp v).1 (mem_K.mp u).1,full_mul,abs_mul] at d
  exact le_antisymm (compact_det_le H u)
    (d.symm.trans_le (mul_le_of_le_one_left (abs_nonneg _) (compact_det_le H v)))

theorem scaled_det (m : Realises H a A) (d : 0 < A.det)
    (hb : b ∈ K (fullGroup H.horizontal)) (hs : 0 < s) (h : ∀ x, a x = s • b x) :
    A.det = s^H.dimension := by
  have eq : operator a = s • operator b := ContinuousLinearMap.ext h
  have k := mem_operators.mpr hb
  rw [← abs_of_pos d,← extend_eq m,eq,extend_scalar H (mem_K.mp k).1 hs,
    full_mul,abs_mul,compact_det H k,mul_one,H.det_dilation hs,abs_of_pos (by positivity)]

end QINilpotent.PaperII.CompactCase
