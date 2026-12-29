module

public import QINilpotent.PaperI.OrderedLocal.Symbol

/-! The character test for the first ordered system. Once the regular
frequency coordinates vanish, the residual Hessian would produce a
symmetric matrix of rank one unless its whole symbol vanished. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*}
open Traces Scaling Transport
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L}
    {H : Stratified e δ i c} {v : Basis α ℝ V}
    {A : FrameList F α} {u : ι → Family e μ} {b : Axis F → Family e μ}
    {K : Have F → Family e μ} {m : Family e μ}

namespace Local

variable (h : Local H v ν A u b K m) (red : Reduced T)
include h red

theorem injective (χ : α → ℂ) (ne : χ ≠ 0) (pzero : ∀ l, χ (A.p l) = 0)
    (z : Index F → ℂ) (pair : Matches H v ν (grade F) (fields F u b K m) χ z) : z = 0 := by
  have reg_zero (j : ι) : z (reg F j) = 0 := by
    by_cases hj : Available F j
    · have eq := h.sym_projection pair ⟨j,hj⟩
      rw [pzero,zero_mul] at eq
      exact eq.symm
    exact h.sym_missing pair ⟨j,hj⟩
  have mat_eq (j k : Miss F) :
      χ (A.x k) * χ (A.x j) * z (top F) = ∑ l, entry F j k l • z (mat F l) := by
    have eq := h.sym_second pair j k
    simp only [reg_zero,smul_zero,Finset.sum_const_zero,add_zero,sub_eq_zero] at eq
    exact eq
  obtain ⟨x_zero,b_zero⟩ := matrix_rank F red (fun j => χ (A.x j)) (z (top F))
    (fun l => z (mat F l)) mat_eq
  obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 0 := Function.ne_iff.mp ne
  have top_zero : z (top F) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left ha
    rcases A.cover a with hr | ⟨j,rfl⟩
    · exact h.sym_radical pair a hr
    exact x_zero j
  have k_zero (l : Have F) : z (pot F l) = 0 := by
    have eq := h.sym_first pair l a
    simp only [reg_zero,smul_zero,Finset.sum_const_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left ha
  funext k
  rcases k with (j|l)|(l|_)
  · exact reg_zero j
  · exact congrFun b_zero l
  · exact k_zero l
  exact top_zero

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν] [Finite α]

theorem regular (j : ι)
    (powers : ∀ l, u j ∈ torsion (squareCosts μ) H ν (i (v (A.p l)))) :
    High (Square μ) ν (u j) :=
  eliminate_coordinate A.p (h.injective red) (reg F j) powers

theorem block (j : Axis F)
    (powers : ∀ l, b j ∈ torsion (squareCosts μ) H ν (i (v (A.p l)))) :
    High (Square μ) ν (b j) :=
  eliminate_coordinate A.p (h.injective red) (mat F j) powers

end Local

end Ordered

end QINilpotent.PaperI
