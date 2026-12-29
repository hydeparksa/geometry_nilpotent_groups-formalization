module

public import QINilpotent.PaperI.AreaTruncation.Weights

/-! Products of oppositely weighted square sequences have absolutely bounded partial sums. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {x y : Hilbert μ} {p q : ℕ → Hilbert μ}

structure Absolute (p : ℕ → Hilbert μ) : Prop where
  all : ∀ n : ℕ, All (p n)
  bound : ∃ U, PolyMoments μ U ∧ ∀ n : ℕ, ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range n, |p j ω| ≤ U ω

theorem Absolute.sub (hp : Absolute p) (hq : Absolute q) :
    Absolute (fun n => p n - q n) := by
  obtain ⟨U,hU,b⟩ := hp.bound
  obtain ⟨V,hV,d⟩ := hq.bound
  refine ⟨fun n => (hp.all n).sub (hq.all n),_,hU.add hV,fun n => ?_⟩
  filter_upwards [b n,d n,ae_all_iff.mpr (fun j => Lp.coeFn_sub (p j) (q j))] with ω hb hd he
  refine le_trans ?_ (add_le_add hb hd)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [he,Pi.sub_apply]; exact abs_sub _ _

theorem Absolute.product (hp : Squares p) (hq : Squares q) :
    Absolute (fun n => Areas.product (p n) (q n)) := by
  obtain ⟨U,hU,b⟩ := hp.raw.majorant
  obtain ⟨V,hV,d⟩ := hq.raw.majorant
  refine ⟨fun n => product_all (hp.all n) (hq.all n),_,hU.sq.add hV.sq,fun n => ?_⟩
  filter_upwards [b (Finset.range n),d (Finset.range n),ae_all_iff.mpr
    (fun j => product_ae (hp.all j) (hq.all j))] with ω hb hd he
  refine le_trans ?_ (add_le_add hb hd)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [he,abs_le]
  constructor <;> nlinarith [sq_nonneg (p j ω + q j ω),sq_nonneg (p j ω - q j ω)]

theorem Absolute.opposite (hp : Squares (lower p)) (hq : Squares (raise q))
    (p₁ : ∀ n, All (p n)) (q₁ : ∀ n, All (q n)) :
    Absolute (fun n => Areas.product (p n) (q n)) := by
  have hh := Absolute.product hp hq
  simpa only [lower,raise,product_weights (p₁ _) (q₁ _)] using hh

end QINilpotent.PaperI.Areas
