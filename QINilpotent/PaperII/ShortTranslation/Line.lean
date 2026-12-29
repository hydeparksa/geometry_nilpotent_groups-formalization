module

public import QINilpotent.PaperII.ShortSetup.Frame

/-! A one-parameter subgroup is an exponential line. For a homogeneous source line, all layers of its image are determined by the differential at the origin. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0}

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [FiniteDimensional ℝ L] in
theorem log_line (e : ExpChart G L) {f : ℝ → G} (cont : Continuous f)
    (law : ∀ s t, f (s+t) = f s * f t) (t : ℝ) :
    e.exp.symm (f t) = t • e.exp.symm (f 1) := by
  apply real_parameter (f := fun s => e.exp.symm (f s)) (e.exp.symm.continuous.comp cont)
  have hp (s : ℝ) (n : ℕ) : f s ^ n = f ((n:ℝ)*s) := by
    induction n with
    | zero =>
      have h := law 0 0
      rw [zero_add] at h
      rw [pow_zero,Nat.cast_zero,zero_mul]
      exact mul_left_cancel (a := f 0) ((mul_one _).trans h)
    | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,law]
  intro s t
  apply e.exp.injective
  rw [e.exp.apply_symm_apply]
  refine tendsto_nhds_unique ?_ (e.trotter _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have root (s : ℝ) :
      e.exp ((n:ℝ)⁻¹ • e.exp.symm (f s)) = f ((n:ℝ)⁻¹*s) := by
    apply e.exp.symm.injective
    rw [e.exp.symm_apply_apply,inv_smul_eq_iff₀ hn',← e.log_pow,hp,mul_inv_cancel_left₀ hn']
  rw [root,root,← law,← mul_add,hp,mul_inv_cancel_left₀ hn']

include H in
theorem line_identified {f : G → G} (hf : LipschitzWith K f) (one : f 1 = 1)
    (lim : limitAt D f 1 id) {j : ℕ} {b : ℝ → G} (line : Homogeneous D j b)
    (law : ∀ s t, f (b (s+t)) = f (b s) * f (b t)) : f (b 1) = b 1 := by
  have param := log_line e (f := fun t => f (b t)) (hf.continuous.comp line.cont) law
  apply e.exp.symm.injective
  rw [← H.sum_layers (e.exp.symm (f _)),← H.sum_layers (e.exp.symm (b _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  let p (x : G) := H.layer k (e.exp.symm x)
  have cp : Continuous p := (H.layer k).continuous_of_finiteDimensional.comp e.exp.symm.continuous
  have sp (r : ℝ) (hr : 0 < r) (y : G) : p (D.δ r y) = (r^(k+1)) • p y := by
    unfold p
    rw [Stratified.log_scale hr,H.layer_scale _ hr]
  have add (t : ℝ) : p (increment f 1 (b t)) = t • p (increment f 1 (b 1)) := by
    simp only [p,increment,one,inv_one,one_mul]
    rw [param t,map_smul]
  simpa only [p,increment,one,inv_one,one_mul,id] using
    identify_increment lim cp sp _ (scale_increment hf line cp sp add)

end QINilpotent.PaperII.Short
