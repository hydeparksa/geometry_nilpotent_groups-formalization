module

public import QINilpotent.PaperII.FlagVolume.Vanish

/-! Contract the differential with a homogeneous kernel vector.
It descends to a top form on the quotient, hence is proportional to
the original form. Its dilation weight forces it to vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}

omit [FiniteDimensional ℝ L] in
theorem contract_scale (H : Stratified e D i c) {β : Form L (n+1)} (w : formWeight e D q β)
    (w' : formWeight e D q (β.curryLeft z)) (hz : z ∈ stratum e i j) :
    β.curryLeft z = 0 := by
  let A := D.linear e 2
  have hr : (0 : ℝ) < 2 := by norm_num
  have id : (β.curryLeft (A z)).compContinuousLinearMap A =
      (β.compContinuousLinearMap A).curryLeft z := by
    apply ContinuousAlternatingMap.ext
    intro v
    change β (Matrix.vecCons (A z) (A ∘ v)) = β (A ∘ Matrix.vecCons z v)
    congr 1
    funext l
    cases l using Fin.cases <;> rfl
  unfold A at id
  rw [H.weight hz hr,map_smul,w 2 hr] at id
  change (2:ℝ)^(j+1) • (β.curryLeft z).compContinuousLinearMap (D.linear e 2) =
    (2:ℝ)^q • β.curryLeft z at id
  rw [w' 2 hr,smul_comm] at id
  have h := (smul_right_injective _ (pow_ne_zero q hr.ne')) id
  have k : 1 < (2:ℝ)^(j+1) := one_lt_pow₀ (by norm_num) (by omega)
  exact (smul_eq_zero.mp (show ((2:ℝ)^(j+1)-1) • β.curryLeft z = 0 by
    rw [sub_smul,one_smul,h,sub_self])).resolve_left (sub_ne_zero.mpr k.ne')

theorem Kills.closed (h : Kills K α) (sub : Stable e K)
    (g : Graded H K) (dim : finrank ℝ K + n = finrank ℝ L) (w : formWeight e D q α) :
    Closed e α := by
  by_cases nz : α = 0
  · rw [nz]
    exact map_zero (Homology.differential H n)
  have wt : formWeight e D q (ce e α) := by
    intro r hr
    rw [← ce_pull H (H.linear_ad hr),w r hr,ce_smul]
  apply Kills.above _ dim
  apply kills_of_left
  intro z hz v
  suffices (ce e α).curryLeft z = 0 from DFunLike.congr_fun this v
  rw [← H.sum_layers z,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  apply contract_scale H wt _ (H.layer_mem j z)
  obtain ⟨t,eq⟩ := h.proportional nz (h.contraction H sub (g j _ hz)) dim
  rw [eq]
  intro r hr
  change t • α.compContinuousLinearMap (D.linear e r) = _
  rw [w r hr,smul_comm]

end QINilpotent.PaperII.FlagVolume
