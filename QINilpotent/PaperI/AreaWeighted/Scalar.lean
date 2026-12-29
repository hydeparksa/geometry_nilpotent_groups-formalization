module

public import QINilpotent.PaperI.AreaWeighted.Sum

/-! Scalar representatives of Hilbert-valued families, for expanding fixed multilinear expressions. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X ι : Type*} {B : Set X} {d u : ℝ} {f k : ℕ → X → Ω → ℝ}

def ScalarCost (μ : Measure Ω) (B : Set X) (d : ℝ) (f : ℕ → X → Ω → ℝ) :=
  ∃ x : ℕ → X → Hilbert μ, CostOn B d x ∧ ∀ n, ∀ t ∈ B, ⇑(x n t) =ᵐ[μ] f n t

namespace ScalarCost

theorem cost (h : ScalarCost μ B d f) {x : ℕ → X → Hilbert μ}
    (he : ∀ n, ∀ t ∈ B, ⇑(x n t) =ᵐ[μ] f n t) : CostOn B d x := by
  obtain ⟨_,hk,hg⟩ := h
  exact hk.congr_ae fun n t ht => (hg n t ht).trans (he n t ht).symm

theorem congr (h : ScalarCost μ B d f) (he : ∀ n, ∀ t ∈ B, f n t =ᵐ[μ] k n t) :
    ScalarCost μ B d k := by
  obtain ⟨x,hx,hg⟩ := h
  exact ⟨x,hx,fun n t ht => (hg n t ht).trans (he n t ht)⟩

theorem raise (h : ScalarCost μ B d f) (hd : d ≤ u) : ScalarCost μ B u f := by
  obtain ⟨x,hx,hg⟩ := h
  exact ⟨x,hx.raise hd,hg⟩

theorem zero : ScalarCost μ B d (fun _ _ _ => 0) :=
  ⟨_,.zero,fun _ _ _ => Lp.coeFn_zero _ _ _⟩

theorem add (h : ScalarCost μ B d f) (j : ScalarCost μ B d k) :
    ScalarCost μ B d (fun n t ω => f n t ω + k n t ω) := by
  obtain ⟨x,hx,hg⟩ := h
  obtain ⟨y,hy,hh⟩ := j
  refine ⟨_,hx.add hy,fun n t ht => ?_⟩
  filter_upwards [Lp.coeFn_add (x n t) (y n t),hg n t ht,hh n t ht] with ω hl hr hs
  rw [hl,Pi.add_apply,hr,hs]

theorem mul (h : ScalarCost μ B d f) (j : ScalarCost μ B u k) :
    ScalarCost μ B (d+u) (fun n t ω => f n t ω * k n t ω) := by
  obtain ⟨x,hx,hg⟩ := h
  obtain ⟨y,hy,hh⟩ := j
  refine ⟨_,hx.product hy,fun n t ht => ?_⟩
  filter_upwards [product_ae (hx.all n ht) (hy.all n ht),hg n t ht,hh n t ht] with ω hl hr hs
  rw [hl,hr,hs]

theorem scale (h : ScalarCost μ B d f) (c : ℝ) :
    ScalarCost μ B d (fun n t ω => c * f n t ω) := by
  obtain ⟨x,hx,hg⟩ := h
  refine ⟨_,hx.smul c,fun n t ht => ?_⟩
  filter_upwards [Lp.coeFn_smul c (x n t),hg n t ht] with ω hl hr
  rw [hl,Pi.smul_apply,smul_eq_mul,hr]

end ScalarCost

end QINilpotent.PaperI.Areas
