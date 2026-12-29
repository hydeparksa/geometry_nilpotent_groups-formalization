module

public import QINilpotent.PaperI.MovingRelation.Extent

/-! Control of the rescaled logarithm on all cubic relations, uniformly even at exceptional origins. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)
variable (π : Q.Layer 0 →ₗ[ℝ] V) (restore : ∀ v, β (π v) = v)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Cocycle μ G d}
    (reg : UniformFirst e (ordinary F (Q.project 0))) {A : ℝ≥0}
    (upper : ∀ ω x y, Controls P Q A (x⁻¹*y)
      ((originalMap F ω x)⁻¹ * originalMap F ω y))
variable (Φ : Identification P Q)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (β v).val)
variable (q : W →ₗ[ℝ] M)
    (read : ∀ x ∈ stratum a i 2, q x = a.logHom Q.chart γ hg.cont x)

theorem scale_small (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : M, gauge Q x ≤ A * r^(3/4:ℝ) →
      ‖Q.dil r⁻¹ x‖ ≤ B * r^(-(1/4):ℝ) := by
  let f (z : ℝ × M) := Q.mono 0 z.1 z.2
  have hc : Continuous f :=
    (Q.poly_mono 0 (.linear (LinearMap.fst ℝ ℝ M))
      (.linear (LinearMap.snd ℝ ℝ M))).continuous
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (gauge_compact Q A)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|,abs_nonneg _,fun r hr x hx => ?_⟩
  have pos := zero_lt_one.trans_le hr
  let y := Q.dil (r^(-(3/4):ℝ)) x
  have hy : gauge Q y ≤ A := by
    rw [show y = Q.dil (r^(-(3/4):ℝ)) x from rfl, gauge_dil Q (by positivity : 0 < r^(-(3/4):ℝ)),
      Real.rpow_neg pos.le,inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hx
  let s := r^(-(1/4):ℝ)
  have ps : 0 < s := by unfold s; positivity
  have le : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have he : Q.dil r⁻¹ x = s • Q.mono 0 s y := by
    have hh := Q.mono_scale s (show y ∈ series D 0 from Submodule.mem_top)
    rw [pow_one] at hh
    rw [hh,show y = Q.dil (r^(-(3/4):ℝ)) x from rfl,Q.dil_dil,
      show s = r^(-(1/4):ℝ) from rfl,← Real.rpow_add pos,show -(1/4:ℝ)+ -(3/4) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [he,norm_smul,Real.norm_of_nonneg ps.le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB (s,y) ⟨⟨ps.le,le⟩,hy⟩).trans (le_abs_self _)) ps.le

include hc hg mark read upper in
theorem cubic_small :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω b r, 1 ≤ r → ∀ w, wordCost w ≤ r →
      a.exp.symm (wordPoint S w) ∈ relators a i q →
      ‖Q.dil r⁻¹ (actualLog S d (increments F ρ ω b) w)‖ ≤ B * r^(-(1/4):ℝ) := by
  obtain ⟨J,-,h⟩ := cubic_extent P Q S hc hg Φ mark q read
  obtain ⟨B,hB,g⟩ := scale_small Q (A * (J+1))
  refine ⟨B,hB,fun ω b r hr w hw rel => g _ hr _ ?_⟩
  have hω := upper ω b (b * ρ (wordPoint S w))
  rw [inv_mul_cancel_left] at hω
  refine le_trans hω ?_
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h r hr w hw rel)
    (Real.one_le_rpow hr (by norm_num))) A.coe_nonneg

end QINilpotent.PaperI.Moving
