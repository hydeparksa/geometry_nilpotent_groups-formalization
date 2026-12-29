module

public import QINilpotent.PaperI.MovingError.Recover
public import QINilpotent.PaperI.WordBisection.Cut

/-! Compare an ordinary path and a graded lift of the same first coordinate. A division of a word is also a division of its lifted path. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

structure Coupled (A : ℝ) (x y : List V → M) : Prop where
  pos : 0 ≤ A
  start : x [] = 0 ∧ y [] = 0
  cut : ∀ {w u v}, Division S w u v → ∃ b c,
    x w = d.product (x u,b) ∧ y w = Q.prod 0 (y u) c ∧
    gauge Q b ≤ A * (wordCost v + 1) ∧ gauge Q c ≤ A * (wordCost v + 1) ∧
    Q.pr 0 b = Q.pr 0 c

variable {S Q} {A : ℝ} {x y : List V → M}

namespace Coupled

omit [IsIsometricSMul X X] [FiniteDimensional ℝ V] in
theorem size (h : Coupled Q S A x y) (w : List V) :
    gauge Q (x w) ≤ A * (wordCost w + 1) ∧ gauge Q (y w) ≤ A * (wordCost w + 1) := by
  have div : Division S w [] w := by
    refine ⟨by simp [wordPoint],?_⟩
    intros
    simp [wordPoint,travel]
  obtain ⟨b,c,hx,hy,hb,hc,-⟩ := h.cut div
  rw [hx,hy,h.start.1,h.start.2,ExpChart.product,d.zero,one_mul,d.exp.symm_apply_apply,
    Q.prod_left]
  exact ⟨hb,hc⟩

omit [IsIsometricSMul X X] [FiniteDimensional ℝ V] in
theorem scaled {r : ℝ} (h : Coupled Q S A x y) (hr : 1 ≤ r)
    {w : List V} (hw : wordCost w ≤ r) :
    gauge Q (Q.dil r⁻¹ (x w)) ≤ 2*A ∧ gauge Q (Q.dil r⁻¹ (y w)) ≤ 2*A := by
  have hr' := zero_lt_one.trans_le hr
  rw [gauge_dil Q (inv_pos.mpr hr'),gauge_dil Q (inv_pos.mpr hr'),
    inv_mul_le_iff₀ hr',inv_mul_le_iff₀ hr']
  have b : A * (wordCost w + 1) ≤ r * (2*A) :=
    (mul_le_mul_of_nonneg_left (add_le_add hw hr) h.pos).trans_eq (by ring)
  exact ⟨(h.size w).1.trans b,(h.size w).2.trans b⟩

end Coupled

end QINilpotent.PaperI.Moving
