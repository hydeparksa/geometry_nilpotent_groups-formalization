module

public import QINilpotent.PaperII.Relation.Noncommuting
public import QINilpotent.PaperII.Rows.Conclusion

/-! Commuting vectors exponentiate additively. A horizontal
flat is allowed to have a kernel. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] V}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem commute_smul (law : smoothLaw e) {a b : L} (h : e.ad a b = 0) (t s : ℝ) :
    Commute (e.exp (t • a)) (e.exp (s • b)) := by
  have der (r : ℝ) : HasDerivAt (fun z : ℝ => e.Ad (e.exp (z • a)) b) 0 r := by
    have d := ExpChart.Ad_deriv law a b r
    have p := ExpChart.Ad_ad law (e.exp (r • a)) a b
    rw [h,map_zero,e.Ad_line] at p
    rwa [← p] at d
  have c := is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) t 0
  rw [zero_smul,e.zero,e.Ad_one] at c
  have g := e.exp_Ad (e.exp (t • a)) (s • b)
  rw [map_smul,c] at g
  exact (mul_inv_eq_iff_eq_mul.mp g.symm)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem exp_add (law : smoothLaw e) {a b : L} (h : e.ad a b = 0) :
    e.exp (a+b) = e.exp a * e.exp b := by
  refine tendsto_nhds_unique (e.trotter a b) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n : ℝ) ≠ 0 := by positivity
  rw [(commute_smul law h _ _).mul_pow,e.nat_pow,e.nat_pow,
    smul_smul,smul_smul,mul_inv_cancel₀ nz,one_smul,one_smul]

def Flat (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : E →L[ℝ] V) :=
  ∀ s t, e.ad (i (T s)) (i (T t)) = 0

noncomputable def sheet (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : E →L[ℝ] V) (x : G) (s : E) :=
  x * e.exp (i (T s))

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Flat.line (p : Flat e i T) (law : smoothLaw e) (x : G) (s t : E) (r : ℝ) :
    sheet e i T x (s + r • t) = sheet e i T x s * e.exp (r • i (T t)) := by
  unfold sheet
  rw [map_add,map_add,exp_add law (p _ _),map_smul,map_smul,mul_assoc]

omit [FiniteDimensional ℝ L] in
theorem sheet_cont (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : E →L[ℝ] V) (x : G) :
    Continuous (sheet e i T x) :=
  continuous_const.mul (e.exp.continuous.comp (i.continuous_of_finiteDimensional.comp T.continuous))

variable [IsIsometricSMul G G] [FiniteDimensional ℝ E]

theorem Flat.lip (p : Flat e i T) (H : Stratified e D i c) (x : G) :
    ∃ K : ℝ≥0, LipschitzWith K (sheet e i T x) := by
  let f := fun t => e.exp (i (T t))
  have ct : Continuous f :=
    e.exp.continuous.comp (i.continuous_of_finiteDimensional.comp T.continuous)
  obtain ⟨K,b⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (ct.dist (continuous_const (y := 1))).continuousOn
  refine ⟨K.toNNReal,LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  by_cases eq : s = t
  · simp [eq]
  have z := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  have m : ‖s-t‖⁻¹ • (s-t) ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ z.ne']
  have u := (le_abs_self _).trans ((b _ m).trans (Real.le_coe_toNNReal K))
  have sc := D.scale z (f (‖s-t‖⁻¹ • (s-t))) 1
  change dist (D.δ _ (e.exp (H.horizontal.incl (T (‖s-t‖⁻¹ • (s-t)))))) _ = _ at sc
  rw [map_one,H.horizontal.dilate z,← T.map_smul,smul_smul,mul_inv_cancel₀ z.ne',one_smul] at sc
  have g : sheet e i T x s = sheet e i T x t * e.exp (i (T (s-t))) := by
    simpa only [one_smul,add_sub_cancel] using p.line H.smooth x t (s-t) 1
  have de : dist (sheet e i T x t * f (s-t)) (sheet e i T x t) =
      dist (f (s-t)) 1 := by simpa using dist_mul_left (sheet e i T x t) (f (s-t)) 1
  rw [g,dist_eq_norm]
  exact de.le.trans (sc.le.trans ((mul_le_mul_of_nonneg_left u z.le).trans_eq (mul_comm _ _)))

end QINilpotent.PaperII.Graph
