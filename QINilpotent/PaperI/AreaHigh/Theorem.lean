module

public import QINilpotent.PaperI.AreaHigh.Affine

/-! Paper I §4, the affine estimate on a box. A single translated test gives the remainder on each compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}
variable {A : ι → ℕ → Hilbert μ} {F : ℕ → G → Hilbert μ}
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
variable [IsInvInvariant ν] [IsProbabilityMeasure μ] (hs : S.Strong)
    {C q : ℝ} (P : Spatial S) (h : Shrinks σ e C q)


structure AffineEstimate (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (ν : Measure G) [IsHaarMeasure ν] (σ : DyadicLaw G) (hs : S.Strong) (F : ℕ → G → Hilbert μ)
    (hf : ∀ n, Continuous (F n)) (A : ι → ℕ → Hilbert μ) : Prop where
  approximation : Approximation H v σ S F A
  split : ∀ j, SplitDerivative ν σ hs (stratifiedLaw H) (i (v j))
    (paired ν F hf) → Squares (A j)
  residual : SquareBoxes ν (remainder H v F A)
  maximal : MaximalBoxes ν F
  high : High (e := e) (Square μ) (ν.map e.exp.symm) (paired ν F hf)

include P h in
theorem affine (hp : 0 < s) (hf : Continuous f) (ha : Scaling.Additive S f)
    (hB : BoxCost u (sample σ f))
    (hd : ∀ j, Alternative ν σ hs (stratifiedLaw H) (i (v j))
      (paired ν (normalised σ s f) (normalised_cont σ s hf))) :
    ∃ A : ι → ℕ → Hilbert μ, AffineEstimate H v ν σ hs (normalised σ s f)
      (normalised_cont σ s hf) A := by
  obtain ⟨A,k,b⟩ := affine_approximation H v P h hp hf ha hB hd
  obtain ⟨j,l⟩ := k.boxes (ν := ν) H v hs P h
  exact ⟨A,k,b,j,l,k.high H v hs P h⟩

include P h in
theorem AffineEstimate.product_fixed {hf : ∀ n, Continuous (F n)}
    (k : AffineEstimate H v ν σ hs F hf A) {x : Hilbert μ} (hx : PolyMoments μ x) :
    High (e := e) (Square μ) (ν.map e.exp.symm)
      (paired ν (fun n g => product (F n g) (shifted σ S x n g))
        (fun n => ((k.approximation.regular n).product (shifted_regular σ P hs hx.all n)).continuous)) :=
  k.approximation.high_product H v hs P h hx

include P h in
theorem AffineEstimate.product_square {hf : ∀ n, Continuous (F n)}
    (k : AffineEstimate H v ν σ hs F hf A) (ha : Squares a) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 0
      (paired ν (fun n g => product (F n g) (shifted σ S (a n) n g))
        (fun n => ((k.approximation.regular n).product
          (shifted_regular σ P hs (ha.all n) n)).continuous)) :=
  k.maximal.product _ (square_shifted P hs h (stratifiedLaw H) ha)
    k.approximation.regular (fun n => shifted_regular σ P hs (ha.all n) n)

end QINilpotent.PaperI.Areas
