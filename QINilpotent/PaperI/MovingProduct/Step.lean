module

public import QINilpotent.PaperI.MovingProduct.Factors

/-! One telescoping step for all radii. Its cost is proportional to the scale ratio supplied by the jump. -/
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

noncomputable def fee (X : ι → V) (K L : ℝ) (i : ι) :=
  OrthogonalAction.cost μ (testField W.H.smooth univ (W.i (X i)) χ) *
    (K*(L+1)) * K^(Fintype.card ι) +
  OrthogonalAction.cost μ χ * (K*(L+1)) * ((Fintype.card ι : ℝ) * K^(Fintype.card ι))

include p h

theorem Bounds.change (i : ι) {s t : ι → ℝ} (hs : q ≤ s)
    (hi : s i = q i) (ht : t i = u i) (same : ∀ j, j ≠ i → t j = s j) :
    |joint W μ χ φ X F R t - joint W μ χ φ X F R s| ≤
      fee (W := W) (μ := μ) χ X K L i * δ := by
  let g (x : W.G) := ∏ j ∈ Finset.univ.erase i, grad W μ φ (s j) (X j) (F j) x
  obtain ⟨G,hG,e₀,e₁⟩ := p.remainder h i hs
  have eq (a : ι → ℝ) (e : ∀ j, j ≠ i → a j = s j) :
      joint W μ χ φ X F R a =
        weight W μ χ R (fun x => grad W μ φ (a i) (X i) (F i) x * g x) := by
    unfold joint
    apply congrArg (weight W μ χ R)
    ext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by rw [e j (Finset.mem_erase.mp hj).1])
  obtain ⟨hd,hf⟩ := p.increment h i
  have ce (r : ℝ) (hr : 0 < r) : Continuous (fun x => grad W μ φ r (X i) (F i) x * g x) :=
    (smoothAt_grad W μ hr (p.cont i) φ _).deriv.mul hG.cont
  rw [eq t same,eq s (fun _ _ => rfl),hi,ht,← weight_sub W μ h.outer χ
    (ce _ ((h.pos i).trans_le (h.high i))) (ce _ (h.pos i))]
  simp only [← sub_mul]
  exact absorb W μ χ h.outer (h.pos i) (h.boundary i) hd hG hf e₀ e₁

theorem Bounds.step {B : ℝ} (cap : ∀ i, fee (W := W) (μ := μ) χ X K L i ≤ B) :
    |joint W μ χ φ X F R u - joint W μ χ φ X F R q| ≤
      (Fintype.card ι:ℝ) * B * δ := by
  let a (S : Finset ι) (i : ι) := if i ∈ S then u i else q i
  let J := joint W μ χ φ X F R
  have sub (S : Finset ι) : q ≤ a S := fun i => by
    unfold a
    split
    · exact h.high i
    · exact le_rfl
  have est (S : Finset ι) : |J (a S) - J q| ≤ S.card * B * δ := by
    induction S using Finset.induction_on with
    | empty => simp [a]
    | @insert i S hi ih =>
      have he := p.change χ h i (t := a (insert i S)) (sub S) (by simp [a,hi])
        (by simp [a]) (fun j hj => by simp [a,hj])
      refine (abs_sub_le _ (J (a S)) _).trans ?_
      rw [Finset.card_insert_of_notMem hi,Nat.cast_succ]
      exact (add_le_add (he.trans (mul_le_mul_of_nonneg_right (cap i) h.nonneg)) ih).trans_eq
        (by ring)
  simpa only [a,Finset.mem_univ,ite_true,Finset.card_univ] using est Finset.univ

end QINilpotent.PaperI.Moving
