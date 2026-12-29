module

public import QINilpotent.PaperI.MovingProduct.Envelope

/-! At a given step one factor changes. The other radii may already have moved to their new values. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
    (χ φ : Kernel W.e) (X : ι → V) (F : ι → W.G → ℝ)

variable {W μ φ X F} {κ K R L δ : ℝ} {q u : ι → ℝ}
    (p : Bounds W μ φ X F κ K) (h : Jump q u R κ L δ)

omit [Fintype ι] in
include h in
theorem Jump.pos (i : ι) : 0 < q i := zero_lt_one.trans_le (h.low i)

include p h

omit [Fintype ι] [BorelSpace W.G] [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ] in
theorem Bounds.others (i : ι) {s : ι → ℝ} (hs : q ≤ s) (j : ι) (hne : j ≠ i) (x : W.G) :
    |mixed W μ φ (s j) (X j) (X i) (F j) x| ≤ K * (δ / q i) := by
  have hj := h.low j
  have hsj := hj.trans (hs j)
  have hk := zero_le_one.trans p.one
  rcases lt_or_gt_of_ne hne with le|le
  · have hm := Real.rpow_le_rpow (h.pos j).le (hs j) (by linarith [p.pos] : 0 ≤ 1+κ)
    exact (p.earlier j i le _ hsj x).trans
      (raise_div hk le_rfl (Real.rpow_pos_of_pos (h.pos j) _) hm (h.pos i) (h.before i j le))
  · exact (p.first j i _ hsj x).trans
      (raise_div hk le_rfl (h.pos j) (hs j) (h.pos i) (h.after i j le))

omit [IsMulRightInvariant μ] in
theorem Bounds.remainder (i : ι) {s : ι → ℝ} (hs : q ≤ s) :
    let g (x : W.G) := ∏ j ∈ Finset.univ.erase i, grad W μ φ (s j) (X j) (F j) x
    ∃ G : W.G → ℝ, Directional W.e (W.i (X i)) g G ∧
      (∀ x, |g x| ≤ K^(Fintype.card ι)) ∧
      ∀ x, |G x| ≤ (Fintype.card ι : ℝ) * K^(Fintype.card ι) * (δ/q i) := by
  intro g
  let T := Finset.univ.erase i
  have bound j x := p.bound j _ ((h.low j).trans (hs j)) x
  obtain ⟨G,hG,e⟩ := product_rule (K := K) (δ := δ/q i)
    (f := fun j => grad W μ φ (s j) (X j) (F j))
    (g := fun j => mixed W μ φ (s j) (X j) (X i) (F j)) T
    (fun j _ => grad_mixed W μ ((h.pos j).trans_le (hs j)) (p.cont j) φ _ _)
    (fun j _ => bound j) (fun j hj => p.others h i hs j (Finset.mem_erase.mp hj).1)
  have hn : T.card ≤ Fintype.card ι := Finset.card_le_univ _
  have hK := pow_le_pow_right₀ p.one hn
  refine ⟨G,hG,fun x => (prod_bound T (fun j _ => bound j x)).trans hK,fun x => ?_⟩
  have hk := zero_le_one.trans p.one
  exact (e x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hn) hK (by positivity) (by positivity))
    (div_nonneg h.nonneg (h.pos i).le))

omit [Fintype ι] [IsMulRightInvariant μ] in
theorem Bounds.increment (i : ι) :
    let f (x : W.G) := smoothAt W μ φ (u i) (F i) x - smoothAt W μ φ (q i) (F i) x
    let d (x : W.G) := grad W μ φ (u i) (X i) (F i) x - grad W μ φ (q i) (X i) (F i) x
    Directional W.e (W.i (X i)) f d ∧ ∀ x, |f x| ≤ (K * (L+1)) * q i := by
  intro f d
  refine ⟨(smoothAt_grad W μ ((h.pos i).trans_le (h.high i)) (p.cont i) φ (X i)).sub
    (smoothAt_grad W μ (h.pos i) (p.cont i) φ (X i)),fun x => ?_⟩
  have a₀ := p.approx i _ (h.low i) x
  have a₁ := p.approx i _ ((h.low i).trans (h.high i)) x
  have a₂ := mul_le_mul_of_nonneg_left (h.size i) (zero_le_one.trans p.one)
  rw [abs_sub_comm] at a₀
  unfold f
  exact (abs_sub_le _ (F i x) _).trans ((add_le_add (a₁.trans a₂) a₀).trans_eq (by ring))

end QINilpotent.PaperI.Moving
