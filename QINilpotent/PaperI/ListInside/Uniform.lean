module

public import QINilpotent.PaperI.ListInside.Integral
public import QINilpotent.PaperI.ListInside.Centre

/-! Uniformity in the test. The square majorant is fixed before the choice
of the mass-zero smooth test, and after the choice of its support. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsHaarMeasure ν] [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} {x : Hilbert μ} {u : ℕ → Hilbert μ}
    {f : ℕ → G → Hilbert μ} {D ρ : ℝ}

def OnKernels (e : ExpChart G L) (ν : Measure G) (f : ℕ → G → Hilbert μ) : Prop :=
  ∀ R N : ℝ, ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ k : C_c(G, ℝ), Regular e R N k → (∫ g, k g ∂ν = 0) →
      (∀ i, HasMoments μ ((∫ g, k g • f i g ∂ν : Hilbert μ) : Ω → ℝ)) ∧
      ∀ n : ℕ, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        lpNorm (squareNorm (Finset.range n)
          (fun i => ((∫ g, k g • f i g ∂ν : Hilbert μ) : Ω → ℝ))) p μ ≤ K p

theorem OnKernels.tested (h : OnKernels e ν f) (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hf : ∀ n, Continuous (f n)) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1 (fun n => pair ν (f n) (hf n)) := by
  intro K hK
  obtain ⟨P,F,R,N,m,C,b,z,_,d⟩ := centred_expansion hν hK
  obtain ⟨J,c,a⟩ := h R N
  let V := fun i t => ∫ g, F t g • f i g ∂ν
  have ct (i : ℕ) : Continuous (V i) := b.continuous ν (hf i)
  have ai (i : ℕ) : Integrable (fun t => |V i t|) P.κ :=
    ((ct i).sup (ct i).neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have sq := integral_moduli c ai
    (fun i t => (a (F t) (b.regular t) (z t)).1 i)
    (fun t => (a (F t) (b.regular t) (z t)).2)
  refine ⟨m,_,sq.scale C,fun φ hs ha hj n => ?_⟩
  obtain ⟨w,hw,q,eq⟩ := d φ hs ha hj
  rw [pair_apply,b.exchange ν (hf n) hw eq]
  have i : Integrable (fun t => w t • V n t) P.κ :=
    (hw.smul (ct n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have B := modulus_dominate i (ai n) q
  filter_upwards [(Lp.coeFn_le _ _).mpr B,
    Lp.coeFn_abs (∫ t, w t • V n t ∂P.κ : Hilbert μ),
    Lp.coeFn_smul C (∫ t, |V n t| ∂P.κ : Hilbert μ)] with ω ho e k
  exact e.ge.trans (ho.trans_eq k)

end QINilpotent.PaperI.Transfer
