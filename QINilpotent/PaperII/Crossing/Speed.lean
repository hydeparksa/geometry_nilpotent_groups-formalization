module

public import QINilpotent.PaperII.Crossing.Approximation

/-! The speed of the test along the inverse line is the cofactor
pairing divided by the signed Jacobian. The difference quotients
are uniform over the nearby sheets of a centred window. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {y : V} {A : G →* G} {R δ ε : ℝ}

noncomputable def flux (H : Stratified e D i c) (F : G → G) (f : G → ℝ) (v : V) (x : G) :=
  gradient e f x (i (H.cofactorField F v x))

noncomputable def speed (H : Stratified e D i c) (F : G → G) (f : G → ℝ) (v : V) (x : G) :=
  (signed e D F x)⁻¹ * flux H F f v x

omit [FiniteDimensional ℝ V] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem pairing (j : signed e D F x ≠ 0) :
    speed H F f v x * signed e D F x = flux H F f v x := by
  rw [speed,mul_comm (signed e D F x)⁻¹,mul_assoc,inv_mul_cancel₀ j,mul_one]

omit [FiniteDimensional ℝ V] in
theorem slope (H : Stratified e D i c) (l : LocallyLipschitz F)
    (m : pansuAt D F x) (j : signed e D F x ≠ 0) (k : Fits F U W x)
    (a : Weak.smooth e f) (b : LipschitzWith C f) (v : V) (p : 0 < ε) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), ∀ z ∈ U, F z = path H.horizontal (F x) v r →
      dist (r⁻¹ * (f z - f x)) (speed H F f v x) < ε := by
  let y := (signed e D F x)⁻¹ • H.cofactorField F v x
  have t : H.pansuBlock F x y = v := by
    simp only [y,map_smul,H.block_cofactor l,inv_smul_smul₀ j]
  have d : HasDerivAt (fun r => f (path H.horizontal x y r)) (speed H F f v x) 0 := by
    have d := field_zero H.smooth a x (i y)
    change HasDerivAt _ (gradient e f x (i y)) 0 at d
    simp only [y,map_smul,smul_eq_mul] at d
    simpa only [path,Horizontal.lift,show H.horizontal.incl = i from rfl,map_smul,speed,flux,y]
      using! d
  have w := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp d) (ε/2) (half_pos p)
  simp only [zero_add,line_zero,smul_eq_mul] at w
  have q : 0 < ε/2 / (C+1:ℝ) := by positivity
  filter_upwards [w,approximate H l m j k t q,self_mem_nhdsWithin] with r u h n z hz e
  have hr : 0 < |r| := abs_pos.mpr n
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add ?_ u).trans_eq (add_halves ε))
  rw [Real.dist_eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_inv,← Real.dist_eq,
    inv_mul_lt_iff₀ hr]
  have s := h z hz e
  refine (b.dist_le_mul _ _).trans_lt ?_
  have e' : 0 < (C+1:ℝ) := by positivity
  rw [← mul_div_assoc,lt_div_iff₀ e'] at s
  linarith [dist_nonneg (x := z) (y := path H.horizontal x y r)]

end QINilpotent.PaperII.Crossing
