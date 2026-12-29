module

public import QINilpotent.PaperI.AreaHigh.Coordinates

/-! Multiplying a normalised increment by a shifted fixed field preserves the high estimate. -/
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

variable {x : Hilbert μ}

include hs P h

theorem Approximation.high_product (k : Approximation H v σ S F A) (hx : PolyMoments μ x) :
    High (e := e) (Square μ) (ν.map e.exp.symm)
      (paired ν (fun n g => product (F n g) (shifted σ S x n g))
        (fun n => ((k.regular n).product (shifted_regular σ P hs hx.all n)).continuous)) := by
  have r := shifted_regular σ P hs (show All x from hx.all)
  have he := ((k.boxes (ν := ν) H v hs P h).1.product (e := e) (ν.map e.exp.symm)
    (maximal_shifted P hs h (stratifiedLaw H) hx) (k.residual H v) r).high
  have hl := linear_high H v r k.maximal
    (h.tested_single hs P (stratifiedLaw H) (ν := ν) inferInstance hx).high (k.linear H v)
  have hh := he.add (squareCosts μ) hl
  rw [← paired_add] at hh
  convert hh using 1
  apply paired_congr
  intro n g
  rw [← add_product ((k.residual H v n).all g) ((k.linear H v n).all g) ((r n).all g),
    remainder,sub_add_cancel]

theorem Approximation.high (k : Approximation H v σ S F A) :
    High (e := e) (Square μ) (ν.map e.exp.symm)
      (paired ν F (fun n => (k.regular n).continuous)) := by
  have hc := PolyMoments.const (μ := μ) (1 : ℝ)
  let u := asVector hc.all
  have hx : PolyMoments μ u := asVector_poly hc
  convert k.high_product (ν := ν) H v hs P h hx using 1
  apply paired_congr
  intro n g
  have ht : All (shifted σ S u n g) := P.all (σ.act n g) (show All u from hx.all)
  have hu : ⇑(shifted σ S u n g) =ᵐ[μ] (fun _ => (1 : ℝ)) :=
    (P.apply (σ.act n g) u).trans ((P.mp _).quasiMeasurePreserving.ae_eq_comp (asVector_ae hc.all))
  apply Lp.ext
  filter_upwards [product_ae ((k.regular n).all g) ht,hu] with ω hb he
  rw [hb,he,mul_one]

end QINilpotent.PaperI.Areas
