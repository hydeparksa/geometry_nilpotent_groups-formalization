module

public import QINilpotent.PaperI.OrderedSymbol.Terms

/-! The formal degrees in the three-letter test.
An equation is recorded together with its value at a fixed character. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open FiniteType ComplexPair Scaling Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Stratified e δ i c} {v : Basis (Fin 3) ℝ V}
    {k d : ℕ} {u f g : Family e μ} {χ : Fin 3 → ℂ} {z : Unit → ℂ} {s t : ℂ}

def degrees (k : ℕ) : Fin 3 → ℕ := ![1,k+1,1]

def Witness (H : Stratified e δ i c) (v : Basis (Fin 3) ℝ V) (k : ℕ)
    (u : Family e μ) (χ : Fin 3 → ℂ) (z : Unit → ℂ) (d : ℕ) (f : Family e μ) (s : ℂ) : Prop :=
  ∃ r : Row (Fin 3) Unit, (grading (degrees k) (fun _ => 0)).pure d r ∧
    evaluate (operators μ H v) (fun _ => ofReal u) r = ofReal f ∧ symbol χ z r = s

namespace Witness

theorem zero : Witness H v k u χ z d 0 0 :=
  ⟨0,.zero _ _,by simp,by simp⟩

theorem sub (h : Witness H v k u χ z d f s) (h' : Witness H v k u χ z d g t) :
    Witness H v k u χ z d (f-g) (s-t) := by
  obtain ⟨r,hr,er,sr⟩ := h
  obtain ⟨q,hq,eq,sq⟩ := h'
  exact ⟨r-q,hr.sub hq,by rw [map_sub,er,eq,map_sub],by rw [map_sub,sr,sq]⟩

theorem smul (h : Witness H v k u χ z d f 0) (a : ℝ) :
    Witness H v k u χ z d (a • f) 0 := by
  obtain ⟨r,hr,er,sr⟩ := h
  refine ⟨(a:ℂ) • r,hr.smul _,?_,by rw [map_smul,sr,smul_zero]⟩
  rw [map_smul,er,map_smul]
  apply ComplexPair.ext
  intro w
  rw [part_smul,part_real,ofReal_part,ofReal_part,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,mul_comm,smul_smul]

theorem sum {w : ℕ → Family e μ} (S : Finset ℕ)
    (h : ∀ i ∈ S, Witness H v k u χ z d (w i) 0) :
    Witness H v k u χ z d (∑ i ∈ S, w i) 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert j S hj ih =>
    rw [Finset.sum_insert hj,← sub_neg_eq_add,← neg_one_smul ℝ]
    have r := (h _ (Finset.mem_insert_self _ _)).sub
      ((ih fun _ hi => h _ (Finset.mem_insert_of_mem hi)).smul (-1))
    rwa [sub_zero] at r

theorem unit : Witness H v k u χ z 0 u (z ()) := by
  refine ⟨term [] (),term_pure _ _ [] (),?_,?_⟩
  · rw [evaluate_term,word_nil,one_apply_eq_self]
  · rw [symbol_term,List.map_nil,List.prod_nil,one_mul]

theorem prefix_letter (h : Witness H v k u χ z d f s) (j : Fin 3) :
    Witness H v k u χ z (degrees k j+d) (letter H v j f) (χ j * s) := by
  obtain ⟨r,hr,er,sr⟩ := h
  refine ⟨prepend j r,(prepend_degree _ _ _).pure hr,?_,by rw [symbol_prepend,sr]⟩
  rw [evaluate_prepend,er,operators,extend_real]

theorem power (h : Witness H v k u χ z d f s) (j : Fin 3) (n : ℕ) :
    Witness H v k u χ z (n * degrees k j+d) ((letter H v j ^ n) f) (χ j ^ n * s) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_assoc,Nat.succ_mul,add_comm (n * _),add_assoc]
    exact ih.prefix_letter _

end Witness

end Exterior

end QINilpotent.PaperI
