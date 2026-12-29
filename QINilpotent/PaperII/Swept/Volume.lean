module

public import QINilpotent.PaperII.Swept.Line

/-! Sweeping a null set gives a null subset of the product.
The estimate uses the product metric on the source, without
requiring the sweep itself to be Lipschitz. -/
@[expose] public section
namespace QINilpotent.PaperII.Swept
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S : Set G}
    {v : V} {x y : G} {r s t : ℝ} {k l C : ℝ≥0}
variable [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ] [IsMulRightInvariant μ]

omit [SecondCountableTopology G] in
theorem ball_bound (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (a : LipschitzWith C (path P 1 v)) (u : LipschitzOnWith k F S) (b : LipschitzOnWith l f S)
    {R : ℝ≥0} (q : (C+k+1 : ℝ) * 4 ≤ R) (j : (l+1 : ℝ) * 4 ≤ R)
    (m : x ∈ S) (s : ℝ) (hr : 0 < r) :
    (μ.prod volume) (sweep P v F f '' ((S ×ˢ univ) ∩ ball (x,s) (4*r))) ≤
      (R : ENNReal) * ((μ.map (D.δ R).symm).prod volume) (ball (x,s) r) := by
  let A := (fun z => z * P.lift ((-s) • v)) ⁻¹' ball (F x) (R * r)
  have incl : sweep P v F f '' ((S ×ˢ univ) ∩ ball (x,s) (4*r)) ⊆
      A ×ˢ ball (f x) (R * r) := by
    rintro _ ⟨⟨y,t⟩,⟨⟨n,_⟩,h⟩,rfl⟩
    rw [← ball_prod_same] at h
    constructor
    · change dist (path P (F y) v t * P.lift ((-s) • v)) (F x) < _
      refine (near a u m n h.1 h.2).trans_le ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right q hr.le
    change dist (f y) (f x) < _
    have w : dist y x < 4*r := h.1
    refine (b.dist_le_mul y n x m).trans_lt ?_
    have t := mul_le_mul_of_nonneg_left w.le l.coe_nonneg
    have d := mul_le_mul_of_nonneg_right j hr.le
    linarith
  have p : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) j
  apply (measure_mono incl).trans_eq
  rw [← ball_prod_same,prod_prod,prod_prod,show μ A = μ (ball (F x) (R * r))
    from measure_preimage_mul_right _ _ _,D.ball_measure μ p x (F x) r,
    Real.volume_ball,Real.volume_ball,mul_left_comm (2:ℝ),
    ENNReal.ofReal_mul R.coe_nonneg,ENNReal.ofReal_coe_nnreal]
  exact mul_left_comm _ _ _

theorem null [LocallyCompactSpace G] (P : Horizontal e D V) (v : V)
    (u : LipschitzOnWith k F S) (b : LipschitzOnWith l f S) (n : μ S = 0) :
    (μ.prod volume) (tube P v F f S) = 0 := by
  obtain ⟨C,a⟩ := path_lip P 1 v
  let R : ℝ≥0 := (C + k + l + 1) * 4
  have p : 0 < R := by unfold R; positivity
  have q : (C+k+1 : ℝ) * 4 ≤ R := by simp only [R,NNReal.coe_mul,NNReal.coe_add,
    NNReal.coe_one,NNReal.coe_ofNat]; linarith [l.coe_nonneg]
  have j : (l+1 : ℝ) * 4 ≤ R := by simp only [R,NNReal.coe_mul,NNReal.coe_add,
    NNReal.coe_one,NNReal.coe_ofNat]; linarith [k.coe_nonneg,C.coe_nonneg]
  let ν := μ.map (D.δ R).symm
  have : IsHaarMeasure ν := (D.δ R).symm.isHaarMeasure_map μ
    (D.symm_continuous p) (D.continuous p)
  apply null_image (ρ := ν.prod (volume : Measure ℝ)) p
  · rintro ⟨x,s⟩ m r hr
    exact ball_bound μ a u b q j m.1 s hr
  rw [prod_prod,show ν = (haarScalarFactor ν μ : ENNReal) • μ from
    isMulLeftInvariant_eq_smul _ _,smul_apply,n,smul_zero,zero_mul]

end QINilpotent.PaperII.Swept
