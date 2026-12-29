module

public import QINilpotent.PaperI.TracePairs.Splits

/-! When both variable slots are arbitrary, the tensor weight budget puts all quadratic forms at three halves or below. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    (m : Measured σ R (Coordinates.frame f) (fee f 1))

theorem pair_expand {ι : Type*} [Fintype ι] (c : Coordinates T ι) (F : U →ₗ[ℝ] Dual ℝ U)
    (hx : ∀ x ∈ T.common, ∀ y, F x y = 0)
    (hy : ∀ y ∈ T.common, ∀ x, F x y = 0)
    (mem : ∀ i j, F (c.e i) (c.e j) ≠ 0 → (c.r i).smulRight (c.r j) ∈ C) : F ∈ C := by
  have he : F = ∑ i, ∑ j, F (c.e i) (c.e j) • (c.r i).smulRight (c.r j) := by
    ext x y
    refine (c.expand (F.flip y) (fun x hx' => hx x hx' y) x).trans ?_
    simp only [LinearMap.flip_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [c.expand (F (c.e i)) (fun y hy' => hy _ hy' _) y,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine C.sum_mem fun i _ => C.sum_mem fun j _ => ?_
  by_cases he : F (c.e i) (c.e j) = 0
  · rw [he,zero_smul]; exact C.zero_mem
  exact C.smul_mem _ (mem _ _ he)

omit [Fintype ι] in
theorem fee_one (f : Flag.Frame T ι) (i : ι) : fee f 1 i = (f.w i:ℝ) := one_mul _

omit [Fintype ι] in
theorem fee_nonneg (f : Flag.Frame T ι) (i : ι) : 0 ≤ fee f 1 i := by
  rw [fee_one]
  exact Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1])

theorem last_pair (f : Flag.Frame T ι) (x : U) (i j : ι)
    (h : T.T ((Coordinates.frame f).e i) ((Coordinates.frame f).e j) x ≠ 0) :
    fee f 1 i + fee f 1 j ≤ 3/2 := by
  obtain ⟨k,hk⟩ : ∃ k, T.T (f.e i) (f.e j) (f.e k) ≠ 0 := by
    by_contra! h₀
    have hh : T.T (f.e i) (f.e j) = 0 := f.e.ext fun k => h₀ k
    exact h (DFunLike.congr_fun hh x)
  have he := Kappa.pair_right f k i j hk
  have hh := (Kappa.bounds f k).1
  unfold Kappa.half at *
  rw [fee_one,fee_one]
  linarith

include m in
theorem raw_ordered (I : Letter e σ S Z a) (ha : 0 < a) (hd : 3/2 < d) (x : U) :
    ordered T x ∈ integrals e σ R Z a d := by
  refine pair_expand (Coordinates.frame f) _ (fun _ hx y =>
    T.mem_first.mp (T.common_le_first hx) _ _) (fun _ hy y => T.middle_zero hy _ _) ?_
  intro i j h
  exact Submodule.subset_span ⟨_,_,_,_,rfl,m i,fee_nonneg f i,
    ray_of_box I (m j) ha (div_nonneg (fee_nonneg f j) ha.le) (by rw [mul_div_cancel₀ _ ha.ne']),
    (last_pair f x i j h).trans_lt hd⟩

end QINilpotent.PaperI.Traces
