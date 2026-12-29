module

public import QINilpotent.PaperI.ExteriorWeak.Rotate
public import QINilpotent.PaperI.ExteriorWeak.Orbit

/-! The product rule for an additive increment and a weak stationary
curl. The translated multiplier is a graph test by the cocycle identity. -/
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
variable {x y z : Fourth μ}

variable (e) in
noncomputable def factor (x : Fourth μ) (g : G) :=
  Mark.times (Window.increment R e α g) (R.T g x)

omit [IsTopologicalGroup G] in
theorem factor_cont (x : Fourth μ) : Continuous (factor e R α x) :=
  (Mark.times.continuous.comp Window.increment_cont).clm_apply (R.strong x)

include C strong closed

theorem factor_dual (x u : Fourth μ) (g : G) :
    ⟪factor e R α x g,embed u⟫ = ⟪-embed x,factor e R α u g⁻¹⟫ := by
  have one : Window.increment R e α 1 = 0 := by
    have hh := Window.product C strong closed R 1 1
    rw [one_mul,map_one,one_apply_eq_self] at hh
    exact (add_eq_left.mp hh.symm)
  have he : R.T g⁻¹ (Window.increment R e α g) = -Window.increment R e α g⁻¹ := by
    have hh := Window.product C strong closed R g⁻¹ g
    rw [inv_mul_cancel,one,eq_comm] at hh
    exact eq_neg_of_add_eq_zero_right hh
  rw [factor,factor,times_comm,times_swap,← R.lift,real_inner_comm,S.adj,
    R.prod,he,map_neg,inner_neg_left,real_inner_comm]
  exact inner_neg_right _ _

include graph in
theorem factor_line (x : Fourth μ) (X : L) :
    ScalarLine e X (factor e R α x) u (fun g => -⟪-embed x,slope e R α d u g⁻¹ X⟫) := by
  exact ScalarLine.dual (F := factor e R α u) (H := fun g => slope e R α d u g X)
    (-embed x) (factor_dual R α C strong closed x u)
    (slope_cont R α X) (fun g => product_left R α C strong closed graph g X)

theorem factor_curl (h : StationaryCurl S e X Y (embed x) (embed y) (embed z)) :
    Curl e R X Y (factor e R α y) (factor e R α x)
      (factor e R α z + orbit S (Mark.times (α X) y - Mark.times (α Y) x)) := by
  refine ⟨factor_cont _ _ _,factor_cont _ _ _,(factor_cont _ _ _).add (strong _),fun u d hd =>
    ⟨_,_,factor_line R α C strong closed hd y X,factor_line R α C strong closed hd x Y,
      fun g => ?_⟩⟩
  have hh := (slope_graph R α C strong closed hd g⁻¹).two strong C.smooth _ _ _ _ _ h
  simp only [LinearMap.sub_apply,inner_sub_right] at hh
  have term (a : L) (v : Fourth μ) :
      ⟪orbit S (Mark.times (α a) v) g,embed u⟫ = ⟪embed v,defect R α u g⁻¹ a⟫ := by
    change ⟪S.T g _,embed u⟫ = ⟪embed v,Mark.times (α a) (R.T g⁻¹ u)⟫
    rw [real_inner_comm,S.adj,R.lift,real_inner_comm,times_comm,times_swap]
  rw [Pi.add_apply,inner_add_left,factor_dual R α C strong closed,
    show orbit S (Mark.times (α X) y - Mark.times (α Y) x) g =
      orbit S (Mark.times (α X) y) g - orbit S (Mark.times (α Y) x) g from map_sub _ _ _,
    inner_sub_left,term,term,inner_neg_left,inner_neg_left,inner_neg_left]
  unfold factor
  linarith

end Exterior

end QINilpotent.PaperI
