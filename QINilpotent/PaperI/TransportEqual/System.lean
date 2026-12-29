module

public import QINilpotent.PaperI.TransportEqual.Dual
public import QINilpotent.PaperI.TransportMetric.Theorem

/-! The equal-length first-order system. It suffices to observe the second potential at the vectors of one basis and extend it linearly. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Representatives T E}
    {d : U} (h : Definite T d)

open Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {m : α → U} [FiniteDimensional ℝ L] [MeasurableSpace L]
    {ξ : Measure L} {K : E →ₗ[ℝ] Family e μ} {W : Dual ℝ U →ₗ[ℝ] Family e μ}

def Equation (H : Stratified e δ i c) (v : Basis α ℝ V) (ξ : Measure L)
    (P : Representatives T E) (m : α → U)
    (K : E →ₗ[ℝ] Family e μ) (W : Dual ℝ U →ₗ[ℝ] Family e μ) :=
  ∀ j x, High (Square μ) ξ (letter H v j (K x) - W (P.read (m j) x))

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ L] in
theorem equation_of_basis (F : E → Family e μ)
    (hF : ∀ j x, High (Square μ) ξ (letter H v j (F x) - W (P.read (m j) x))) :
    ∃ K, Equation H v ξ P m K W := by
  let b := Module.finBasis ℝ E
  let K := b.constr ℝ fun l => F (b l)
  have he (l) : K (b l) = F (b l) := b.constr_basis _ _ _
  refine ⟨K,fun j x => ?_⟩
  let R := (letter H v j).comp K - W.comp (P.read (m j))
  change High _ _ (R x)
  rw [← b.sum_repr x,_root_.map_sum]
  refine High.sum (squareCosts μ) _ fun l _ => ?_
  rw [map_smul]
  apply High.smul (squareCosts μ)
  unfold R
  rw [LinearMap.sub_apply,LinearMap.comp_apply,he]
  exact hF j (b l)

namespace Equation

variable (q : Equation H v ξ P m K W) (red : Reduced T)
    (mr : ∀ j, m j ∈ radical T) (my : m Y = d)
include q h red mr my

omit [FiniteDimensional ℝ L] in
theorem intertwines (j : α) : Intertwines H v ξ K Y j (P.row h (m j)) := by
  intro x
  have b := q Y (P.row h (m j) x)
  rw [my,P.read_row h red (mr j)] at b
  simpa only [sub_sub_sub_cancel_right] using (q j x).sub (squareCosts μ) b

omit [FiniteDimensional ℝ L] in
theorem edges : Edges H v ξ K Y :=
  fun j x => ⟨_,q.intertwines h red mr my j x⟩

end Equation

end QINilpotent.PaperI.Transport
