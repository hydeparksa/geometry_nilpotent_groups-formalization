module

public import QINilpotent.PaperI.UpperInitial.Theorem
public import QINilpotent.PaperI.UpperScalar.Theorem

/-! The tested rows, their physical prices, and the obstruction on the definite line. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}

noncomputable def infima (e : ExpChart G L) (X : Axis ι κ Λ → L)
    (u : Dual ℝ U → G → Hilbert μ) := price e X (fun l g p => size p (u l g))

def Excluded (A : Diagonal T ι) (S : Action G (Hilbert μ))
    (u : Dual ℝ U → G → Hilbert μ) :=
  ∀ i, ¬∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g, u (A.x i) g = S.T g x - x

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L]
    {ν : Measure G} [IsHaarMeasure ν] {σ : DyadicLaw G} {R : Potential S T}

def Tested (R : Potential S T) (e : ExpChart G L) (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (l : Dual ℝ U) (s : ℝ) :=
  High (Square μ) (ν.map e.exp.symm) (atHeight s (R.source e ν σ l))

structure Readings (P : Plan A τ κ Λ) (R : Potential S T) (e : ExpChart G L)
    (ν : Measure G) [IsHaarMeasure ν] (σ : DyadicLaw G) (δ q d : ℝ) : Prop where
  x : ∀ i, Tested R e ν σ (A.x i) (d-2)
  p : ∀ i, Tested R e ν σ (A.p i) (d-2)
  upper : ∀ i, Tested R e ν σ (τ.flip (P.big i)) (d-topLen δ q)
  lower : ∀ i, Tested R e ν σ (τ.flip (P.small i)) (d-botLen δ q)
  mixed : ∀ i, A.p i P.y ≠ 0 → Tested R e ν σ (A.x i) (d-3)

end QINilpotent.PaperI.Upper
