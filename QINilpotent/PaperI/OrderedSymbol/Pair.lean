module

public import QINilpotent.PaperI.EstimateMonic.Theorem

/-! A homogeneous row of degree two together with its values on weak
pairings and on a complex character. Both ordered systems use this
same calculus of rows. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open FiniteType ComplexPair Scaling

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α σ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {b : σ → ℕ} {u : σ → Family e μ} {χ : α → ℂ} {z : σ → ℂ}
    {f g : Family e μ} {s t : ℂ}

def Pair (H : Stratified e δ i c) (v : Basis α ℝ V) (b : σ → ℕ)
    (u : σ → Family e μ) (χ : α → ℂ) (z : σ → ℂ) (f : Family e μ) (s : ℂ) : Prop :=
  ∃ r : Row α σ, (grading (fun _ => 1) b).pure 2 r ∧
    evaluate (operators μ H v) (fun k => ofReal (u k)) r = ofReal f ∧ symbol χ z r = s

namespace Pair

theorem zero : Pair H v b u χ z 0 0 :=
  ⟨0,.zero _ _,by simp,by simp⟩

theorem add (h : Pair H v b u χ z f s) (k : Pair H v b u χ z g t) :
    Pair H v b u χ z (f+g) (s+t) := by
  obtain ⟨r,hr,er,sr⟩ := h
  obtain ⟨q,hq,eq,sq⟩ := k
  exact ⟨r+q,hr.add hq,by rw [map_add,er,eq,map_add],by rw [map_add,sr,sq]⟩

theorem sub (h : Pair H v b u χ z f s) (k : Pair H v b u χ z g t) :
    Pair H v b u χ z (f-g) (s-t) := by
  obtain ⟨r,hr,er,sr⟩ := h
  obtain ⟨q,hq,eq,sq⟩ := k
  exact ⟨r-q,hr.sub hq,by rw [map_sub,er,eq,map_sub],by rw [map_sub,sr,sq]⟩

theorem smul (h : Pair H v b u χ z f s) (a : ℝ) :
    Pair H v b u χ z (a • f) (a • s) := by
  obtain ⟨r,hr,er,sr⟩ := h
  refine ⟨(a:ℂ) • r,hr.smul _,?_,by rw [map_smul,sr,Complex.coe_smul]⟩
  rw [map_smul,er,map_smul]
  apply ComplexPair.ext
  intro w
  rw [part_smul,part_real,ofReal_part,ofReal_part,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,mul_comm,smul_smul]

theorem sum {ι : Type*} {w : ι → Family e μ} {a : ι → ℂ} (S : Finset ι)
    (h : ∀ i ∈ S, Pair H v b u χ z (w i) (a i)) :
    Pair H v b u χ z (∑ i ∈ S, w i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert j S hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end Pair

end Ordered

end QINilpotent.PaperI
