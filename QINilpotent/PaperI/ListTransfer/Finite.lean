module

public import QINilpotent.PaperI.ListWeights.Interaction

/-! Paper I §3, the finite-scale estimates in (transfer), together with
the summation estimate and the additional bounds from §4. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)

namespace Control

noncomputable def price (H : Control σ e ν R N) (a : ℝ) :=
  transferCost 1 H.C H.W H.ρ a

noncomputable def read (H : Control σ e ν R N) :=
  Real.sqrt (H.interaction * total H.ρ)

noncomputable def write (H : Control σ e ν R N) :=
  cotlarCost H.C H.interaction H.ρ

omit [FiniteDimensional ℝ L] [BorelSpace L] [BorelSpace G] [IsHaarMeasure ν] in
theorem price_poly {a : ℝ} (ha : 0 ≤ a) : Allowance (H.price a) :=
  transferCost_poly zero_le_one H.dom.bounded H.dom.variation H.shrinks.small ha

omit [FiniteDimensional ℝ L] [BorelSpace L] [BorelSpace G] [IsHaarMeasure ν] in
include H in
theorem one_mem : (1 : G) ∈ disc e R := by
  obtain ⟨a,ha,low⟩ := H.bubble.lower
  have b := low 1 (by simp [mem_disc,show e.exp.symm 1 = 0 by rw [← e.zero]; simp])
  by_contra hn
  exact ha.not_ge (b.trans_eq (H.regular.outside _ hn))

include P H

theorem point (hf : Regular e R N f) (i : ℤ) (x : Hilbert μ) :
    |σ.kernel ν hS f i x| ≤ H.C • σ.kernel ν hS H.k (i+H.d) |x| := by
  have b := H.translate hS P hf (le_refl i) H.one_mem x
  rwa [map_one (σ.act i),S.one] at b

variable [IsProbabilityMeasure μ] [IsInvInvariant ν] {p : ℝ≥0∞}
    {s : Finset ℤ} {u : ℤ → Hilbert μ} {x : Hilbert μ}

theorem diagonal [T2Space G] (hf : Regular e R N f)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Shape.square.field s (fun i => σ.kernel ν hS f i (u i))) p μ ≤
      H.price H.mass p * lpNorm (Shape.square.field s u) p μ :=
  (H.band hS P hf).diagonal ((H.positive hS P).shift H.d) H.mass_nonneg
    (fun i x => (σ.kernel_norm ν hS f i x).trans
      (mul_le_mul_of_nonneg_right (hf.mass ν) (norm_nonneg _))) mu hp ht

theorem analysis [T2Space G] (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (s : Finset ℤ) (mx : HasMoments μ (x : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Shape.square.field s (fun i => σ.kernel ν hS f i x)) p μ ≤
      H.price H.read p * lpNorm x p μ :=
  (H.band hS P hf).analysis ((H.positive hS P).shift H.d)
    (H.almost hS P hf.reverse ((mass_reflect ν f).trans hm)) H.interaction_nonneg
    (σ.kernel_adjoint ν hS f) s mx hp ht

theorem synthesis [T2Space G] (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (∑ i ∈ s, σ.kernel ν hS f i (u i) : Hilbert μ) p μ ≤
      H.price H.write p * lpNorm (Shape.square.field s u) p μ :=
  (H.band hS P hf).synthesis ((H.positive hS P).shift H.d)
    (H.positive hS P).toAverages (H.almost hS P hf hm)
    (H.approx hS P hf hm) H.interaction_nonneg mu hp ht

theorem truncate [T2Space G] (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (Shape.square.field s
      (fun i => σ.kernel ν hS f i (∑ j ∈ headSet s i, u j))) p μ ≤
      H.price H.write p * lpNorm (∑ j ∈ s, |u j| : Hilbert μ) p μ :=
  (H.band hS P hf).truncate ((H.positive hS P).shift H.d)
    (H.positive hS P).toAverages (H.almost hS P hf.reverse ((mass_reflect ν f).trans hm))
    (H.approx hS P hf.reverse ((mass_reflect ν f).trans hm)) H.interaction_nonneg
    (σ.kernel_adjoint ν hS f) mu hp ht

theorem sum (hu : ∀ i ∈ s, 0 ≤ u i)
    (mu : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (∑ i ∈ s, σ.kernel ν hS H.k i (u i) : Hilbert μ) p μ ≤
      H.price (2*H.C) p * lpNorm (∑ j ∈ s, u j : Hilbert μ) p μ :=
  (H.band hS P H.regular).positive ((H.positive hS P).shift H.d)
    (H.positive hS P).toAverages hu mu hp ht

end Control

end QINilpotent.PaperI.Transfer
