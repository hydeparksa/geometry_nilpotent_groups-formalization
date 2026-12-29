module

public import QINilpotent.PaperI.ExteriorWeak.Frame

/-! Multiplying a translated fourth-moment graph vector by an
additive increment. The derivative along the base differs from the graph
derivative precisely by multiplication by the original velocity. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable (R : FourthAction S) (α : L →ₗ[ℝ] Fourth μ) {c : ℕ} (C : CentralFiltration e c)
    (strong : S.Strong) (closed : Scalar.Closed S e (Window.lower α))
    (graph : R.Graph e u d)

variable (e) in
noncomputable def slope (d : L →ₗ[ℝ] Fourth μ) (u : Fourth μ) (g : G) : L →ₗ[ℝ] Hilbert μ :=
  (Mark.times.flip (R.T g u)).toLinearMap.comp (translated e R α g) +
    (times (Window.increment R e α g)).toLinearMap.comp (translated e R d g)

noncomputable def defect (u : Fourth μ) (g : G) : L →ₗ[ℝ] Hilbert μ :=
  (Mark.times.flip (R.T g u)).toLinearMap.comp α

theorem slope_cont (X : L) : Continuous (fun g => slope e R α d u g X) :=
  ((Mark.times.continuous.comp (translated_cont R X)).clm_apply (R.strong u)).add
    ((Mark.times.continuous.comp Window.increment_cont).clm_apply (translated_cont R X))

include C strong closed

theorem increment_left (g : G) (X : L) :
    HasDerivAt (fun t : ℝ => Window.increment R e α (e.exp (t • X) * g))
      (translated e R α g X) 0 := by
  have he (t : ℝ) : e.exp (t • X) * g = g * e.exp (t • e.Ad g⁻¹ X) := by
    rw [← map_smul (e.Ad g⁻¹),e.exp_Ad,inv_inv,← mul_assoc,mul_inv_cancel_left]
  simp_rw [he,Window.product C strong closed]
  exact ((R.T g).hasFDerivAt.comp_hasDerivAt 0 (four_derivative R α _)).const_add _

theorem increment_graph (g : G) :
    R.Graph e (Window.increment R e α g) (translated e R α g - α) := by
  intro X
  have hh := (increment_left R α C strong closed g X).fun_sub
    (four_derivative (e := e) R α X)
  simp_rw [Window.product C strong closed,add_sub_cancel_left] at hh
  exact hh

include graph

theorem slope_graph (g : G) :
    S.Graph e (times (Window.increment R e α g) (R.T g u))
      (slope e R α d u g - defect R α u g) := by
  intro X
  have hh := (increment_graph R α C strong closed g X).prod (translated_graph R graph g X)
  simp only [slope,defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.flip_apply]
  rw [← sub_add_eq_add_sub]
  rw [LinearMap.sub_apply,map_sub] at hh
  exact hh

theorem product_left (g : G) (X : L) :
    HasDerivAt (fun t : ℝ => times (Window.increment R e α (e.exp (t • X) * g))
      (R.T (e.exp (t • X) * g) u)) (slope e R α d u g X) 0 := by
  have hh := (Mark.times.hasFDerivAt.comp_hasDerivAt 0
    (increment_left R α C strong closed g X)).clm_apply (translated_graph R graph g X)
  simp only [Function.comp_apply,zero_smul,e.zero,one_mul,map_one,one_apply_eq_self] at hh
  simp_rw [map_mul,mul_apply_eq_comp]
  exact hh

end Exterior

end QINilpotent.PaperI
