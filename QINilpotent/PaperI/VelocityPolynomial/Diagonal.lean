module

public import QINilpotent.PaperI.VelocityPolynomial.Relative

/-! At a based map the first variation of the polynomial correction is exactly the bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B X Y : ℝ → Ω → M} {x v : Ω → M}

omit [FiniteDimensional ℝ M] in
theorem diagonal_derivative (v x : M) :
    HasDerivAt (fun t : ℝ => correction d (((0:M),x,x) + t • (v,0,0))) (d.ad v x) 0 := by
  simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add,correction,
    sub_self,map_zero,sub_zero,map_smul d.ad,smul_apply,one_smul] using
      (hasDerivAt_id' (0:ℝ)).smul_const (d.ad v x)

include Q

theorem correction_rate (r : Rate μ B (fun _ => 0) v)
    (hx : Approaches μ (𝓝[≠] (0:ℝ)) X x) (hy : Approaches μ (𝓝[≠] (0:ℝ)) Y x) :
    Rate μ (fun t ω => correction d (B t ω,X t ω,Y t ω)) (fun _ => 0)
      (fun ω => d.ad (v ω) (x ω)) := by
  refine ⟨?_,.const _,?_⟩
  · filter_upwards [r.start] with ω h
    rw [h,correction_zero D.smooth]
  obtain ⟨A,hA,eA⟩ := poly_slope (correction_poly Q)
  have ht : Approaches μ (𝓝[≠] (0 : ℝ)) (fun t _ => t) (fun _ => 0) :=
    .deterministic nhdsWithin_le_nhds
  have hz : Approaches μ (𝓝[≠] (0 : ℝ)) (fun _ _ => (0:M)) (fun _ => 0) :=
    .fixed (.const _)
  have hq := r.quot
  simp only [sub_zero] at hq
  have q := ht.pair ((hz.pair (hx.pair hy)).pair (hq.pair (hz.pair hz)))
  apply (q.poly hA).congr
  · filter_upwards [self_mem_nhdsWithin] with t hn
    have ne : t ≠ 0 := hn
    refine Eventually.of_forall fun ω => ?_
    have he := eA t (0,X t ω,Y t ω) (t⁻¹ • B t ω,0,0)
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,smul_inv_smul₀ ne,zero_add,add_zero,
      correction_zero D.smooth,sub_zero] at he
    dsimp only
    rw [sub_zero,he,inv_smul_smul₀ ne]
  · exact Eventually.of_forall fun ω =>
      (poly_slope_at_zero hA eA _ _).unique (diagonal_derivative (v ω) (x ω))

end QINilpotent.PaperI.Scaling
