module

public import QINilpotent.PaperII.ShortTranslation.Descent

/-! A vertical line of weight two contributes no relative third coordinate. The third bracket then detects the entire horizontal difference. -/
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
    [FiniteDimensional ℝ V]

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [FiniteDimensional ℝ V] in
include H in
theorem vertical_increment (left : ∀ v ∈ filtration e i 1, inLie e (leftSet B) v)
    {y : L} (hy : y ∈ filtration e i 1) (x : G) (t : ℝ) :
    increment B x (e.exp (t • y)) = (x⁻¹*B x)⁻¹ * e.exp (t • y) * (x⁻¹*B x) := by
  have hm : e.Ad x y ∈ filtration e i 1 := by
    simpa only [one_smul,e.exp.apply_symm_apply] using H.Ad_preserves (e.exp.symm x) hy 1
  have law : B (e.exp (t • e.Ad x y) * x) = e.exp (t • e.Ad x y) * B x :=
    left _ hm t x
  rw [← map_smul,e.exp_Ad,inv_mul_cancel_right] at law
  rw [increment,law]
  group

theorem third_vanish (hf : LipschitzWith K B)
    (left : ∀ v ∈ filtration e i 1, inLie e (leftSet B) v)
    {y : L} (hy : y ∈ stratum e i 1) (x : G) :
    e.ad (i (H.horizontal.p (x⁻¹ * B x))) y = 0 := by
  let b (t : ℝ) := e.exp (t • y)
  have line : Homogeneous D 2 b := H.grading.line (p := 1) (fun _ hr => H.weight hy hr)
  have inc (t : ℝ) := vertical_increment H left (stratum_le_filtration le_rfl hy) x t
  have add (t : ℝ) : H.truncation.z (increment B x (b t)) =
      t • H.truncation.z (increment B x (b 1)) := by
    unfold b
    rw [inc,inc]
    set u := x⁻¹ * B x
    have eq (s : ℝ) : u⁻¹ * e.exp (s • y) * u = e.exp (s • e.Ad u⁻¹ y) := by
      rw [← map_smul,e.exp_Ad,inv_inv]
    rw [eq,eq]
    simp only [Stratified.truncation,e.exp.symm_apply_apply,one_smul,map_smul]
  have zero : H.truncation.z (increment B x (b 1)) = 0 := by
    have sc := scale_increment hf line H.truncation.cz H.truncation.scale₃ add 2 (by norm_num)
    rw [line.scale _ (by norm_num),mul_one,add] at sc
    by_contra hn
    have := smul_left_injective ℝ hn sc
    norm_num at this
  have p : H.horizontal.p (b 1) = 0 :=
    line.vertical (P := H.horizontal) (A := MonoidHom.id G) le_rfl continuous_id
      (fun _ _ _ => rfl) 1
  have conj := (H.truncation.conjugate p (x⁻¹ * B x)).2
  unfold b at zero conj
  rw [inc,conj] at zero
  simp only [Stratified.truncation,one_smul,e.exp.symm_apply_apply,H.layer_eq hy,
    H.layer_zero (show 1 ≠ 2 by decide) hy,H.second_eval,zero_sub,neg_eq_zero] at zero
  exact zero

theorem id_of_vertical (hf : LipschitzWith K B) (one : B 1 = 1) (first : H.tensor.first = ⊥)
    (left : ∀ v ∈ filtration e i 1, inLie e (leftSet B) v) : ⇑B = id := by
  refine H.map_unique hf LipschitzWith.id one (fun x => ?_)
  have h : H.horizontal.p (x⁻¹*B x) ∈ H.tensor.first :=
    H.tensor.mem_first.mpr fun a b => third_vanish H hf left
      (mem_next_stratum a (mem_first_stratum _ _ b)) x
  rwa [first,Submodule.mem_bot,H.horizontal.add,H.horizontal.inv,neg_add_eq_sub,sub_eq_zero] at h

end QINilpotent.PaperII.Short
