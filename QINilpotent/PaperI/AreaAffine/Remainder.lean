module

public import QINilpotent.PaperI.AreaAffine.Expansion

/-! The affine remainder has a square majorant plus one shifted square field on every compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}

def CompactError (σ : DyadicLaw G) (S : Action G (Hilbert μ)) (F : ℕ → G → Hilbert μ) : Prop :=
  ∃ x : ℕ → Hilbert μ, Squares x ∧ ∀ B : Set G, IsCompact B →
    ∃ M : ℕ → Hilbert μ, Squares M ∧ ∀ n : ℕ, ∀ g ∈ B, |F n g| ≤ M n + |shifted σ S (x n) n g|

noncomputable def remainder (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (F : ℕ → G → Hilbert μ) (A : ι → ℕ → Hilbert μ) (n : ℕ) (g : G) :=
  F n g - linearPart H v A n g

theorem remainder_cont {F : ℕ → G → Hilbert μ} (A : ι → ℕ → Hilbert μ)
    (hF : ∀ n, Continuous (F n)) (n : ℕ) : Continuous (remainder H v F A n) :=
  (hF n).sub (continuous_finsetSum _ fun j _ => (coord_continuous H v j).smul continuous_const)

variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

theorem FirstControl.error [IsProbabilityMeasure μ] (hs : 0 < s) (hf : Continuous f)
    (ha : Scaling.Additive S f)
    (h : FirstControl H v (ν.map e.exp.symm)
      (paired ν (normalised σ s f) (normalised_cont σ s hf)))
    (hφ : Centred (ν.map e.exp.symm) φ) (hB : BoxCost u (sample σ f)) :
    CompactError σ S (remainder H v (normalised σ s f)
      (coefficient H v (paired ν (normalised σ s f) (normalised_cont σ s hf)) φ)) := by
  let w : Family e μ := paired ν (normalised σ s f) (normalised_cont σ s hf)
  have hc : Squares (fun n => w n φ) := h.average_of_box H v hs hf hφ hB
  refine ⟨_,hc,fun B hb => ?_⟩
  obtain ⟨M,hM,he⟩ := (h.uniform H v).family (bounded_correction H v hb φ)
    (fun g _ => balanced_correction H v φ g)
  refine ⟨_,hM.add hc.abs,fun n g hg => ?_⟩
  rw [remainder,affine_expansion H v σ s hf ha hφ.1]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_neg _).le)
  exact (abs_add_le _ _).trans (add_le_add (he g hg n) le_rfl)

end QINilpotent.PaperI.Areas
