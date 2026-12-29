module

public import QINilpotent.PaperI.OrderedSymbol.Terms
public import QINilpotent.PaperI.OrderedTorsion.Theorem

/-! Ordered products of the differences I − aY. The scalar symbol is nonzero whenever no factor vanishes. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Estimates

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}

noncomputable def offsets (I Y : α) : List ℝ → Row α Unit
  | [] => term [] ()
  | a :: w => prepend I (offsets I Y w) - (a:ℂ) • prepend Y (offsets I Y w)

noncomputable def operatorWord (μ : Measure Ω) (H : Stratified e δ i c)
    (X Y : L) (w : List ℝ) : End ℝ (Family e μ) :=
  (w.map fun a => D (μ := μ) (stratifiedLaw H) (X - a • Y)).prod

theorem offsets_pure (I Y : α) (w : List ℝ) :
    (grading (fun _ => 1) (fun _ => 0)).pure w.length (offsets I Y w) := by
  induction w with
  | nil => exact term_pure _ _ [] ()
  | cons a w ih =>
    rw [offsets,List.length_cons,Nat.add_comm]
    exact ((prepend_degree _ _ I).pure ih).sub (((prepend_degree _ _ Y).pure ih).smul _)

theorem offsets_symbol (I Y : α) (w : List ℝ) (χ : α → ℂ) (z : Unit → ℂ)
    (hz : z () ≠ 0) (hn : ∀ a ∈ w, χ I ≠ (a:ℂ) * χ Y) : symbol χ z (offsets I Y w) ≠ 0 := by
  induction w with
  | nil => simpa [offsets,symbol_term] using hz
  | cons a w ih =>
    rw [offsets,map_sub,map_smul,symbol_prepend,symbol_prepend,smul_eq_mul,← mul_assoc,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (hn a List.mem_cons_self))
      (ih fun b hb => hn b (List.mem_cons_of_mem _ hb))

theorem offsets_eval (H : Stratified e δ i c) (v : Basis α ℝ V)
    (I Y : α) (w : List ℝ) (x : Family e μ) :
    evaluate (operators μ H v) (fun _ => ofReal x) (offsets I Y w) =
      ofReal (operatorWord μ H (i (v I)) (i (v Y)) w x) := by
  induction w with
  | nil => rw [offsets,evaluate_term,word_nil,operatorWord,List.map_nil,List.prod_nil]; rfl
  | cons a w ih =>
    rw [offsets,map_sub,map_smul,evaluate_prepend,evaluate_prepend,ih]
    simp only [operators,operatorWord,List.map_cons,List.prod_cons,mul_apply_eq_comp,
      extend_real,map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply]
    congr 1
    apply ComplexPair.ext
    intro z
    rw [part_smul,part_real,ofReal_part,ofReal_part,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,mul_comm,smul_smul]

end QINilpotent.PaperI.Transport
