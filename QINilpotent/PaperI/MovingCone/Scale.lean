module

public import QINilpotent.PaperI.MovingFlag.Letters

/-! Calculus of scaled logarithms along an arbitrary sequence of radii tending to infinity. -/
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

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)

noncomputable def logAt (r : ℝ) (g : G) := P.dil r⁻¹ (e.exp.symm g)

omit [FiniteDimensional ℝ L] in
theorem logAt_neg (r : ℝ) (g : G) : logAt P r g⁻¹ = -(logAt P r g) := by
  unfold logAt
  rw [← map_neg]
  congr 1
  apply e.exp.injective
  rw [e.exp.apply_symm_apply,e.neg,e.exp.apply_symm_apply]

theorem logAt_mul {r : ℝ} (h : r ≠ 0) (x y : G) :
    logAt P r (x*y) = P.prod r⁻¹ (logAt P r x) (logAt P r y) := by
  unfold logAt
  rw [P.prod_scale (inv_ne_zero h),ExpChart.product,e.exp.apply_symm_apply,e.exp.apply_symm_apply]

include hr

theorem logAt_mul_limit {a b : ι → G} {x y : L}
    (ha : Tendsto (fun j => logAt P (r j) (a j)) l (𝓝 x))
    (hb : Tendsto (fun j => logAt P (r j) (b j)) l (𝓝 y)) :
    Tendsto (fun j => logAt P (r j) (a j*b j)) l (𝓝 (P.prod 0 x y)) := by
  have ht := (P.polynomial.continuous.tendsto _).comp
    (hr.inv_tendsto_atTop.prodMk_nhds (ha.prodMk_nhds hb))
  exact ht.congr' ((hr.eventually (eventually_gt_atTop 0)).mono fun j hj =>
    (logAt_mul P hj.ne' _ _).symm)

omit [FiniteDimensional ℝ L] in
theorem logAt_fixed (g : G) :
    Tendsto (fun j => logAt P (r j) g) l (𝓝 0) := by
  have ht := ((P.poly_dil PolynomialMap.identity (.const (e.exp.symm g))).continuous.tendsto
    (0:ℝ)).comp hr.inv_tendsto_atTop
  rw [P.dil_zero] at ht
  exact ht

omit [FiniteDimensional ℝ L] in
theorem logAt_line (x : L) :
    Tendsto (fun j => logAt P (r j) (e.exp (r j • x))) l (𝓝 (P.pr 0 x)) := by
  have hx : x ∈ series C 0 := Submodule.mem_top
  have ht := ((P.poly_mono 0 PolynomialMap.identity (.const x)).continuous.tendsto
    (0:ℝ)).comp hr.inv_tendsto_atTop
  rw [P.mono_limit hx] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
  simpa only [Function.comp_apply,Pi.inv_apply,inv_inv,Nat.zero_add,pow_one,logAt,e.exp.symm_apply_apply] using
    (P.mono_inv (inv_ne_zero hj.ne') hx).symm

theorem logAt_conjugate (x : L) (g : G) :
    Tendsto (fun j => logAt P (r j) ((e.exp (r j • x))⁻¹ * (g * e.exp (r j • x))))
      l (𝓝 0) := by
  have h := logAt_line P hr x
  have h' : Tendsto (fun j => logAt P (r j) (e.exp (r j • x))⁻¹) l (𝓝 (-P.pr 0 x)) := by
    simp_rw [logAt_neg]
    exact h.neg
  have ht := logAt_mul_limit P hr h' (logAt_mul_limit P hr (logAt_fixed P hr g) h)
  rwa [P.prod_left,P.prod_neg] at ht

end QINilpotent.PaperI.Moving
