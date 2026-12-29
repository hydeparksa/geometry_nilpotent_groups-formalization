module

public import QINilpotent.PaperI.MovingLaw.Theorem
public import QINilpotent.PaperI.MovingSource.Onto

/-! Extract a subsequence of the regular translates and prove invariance of its limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open Hull
universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)
    {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)
variable [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [IsMulRightInvariant ν]

variable (χ : Mollifier W.e ν)

variable [MeasurableSpace Ω] [BorelSpace Ω]
variable {R : ℕ → ℝ} {ω : ℕ → Ω} (hr : Tendsto R atTop atTop)


include hr

theorem limit_exists :
    ∃ (s : ℕ → ℕ) (μ : ProbabilityMeasure Ω), StrictMono s ∧ (∀ i, 0 < R (s i)) ∧
      Tendsto (fun i => orbitLaw W ν (T.motion π) (sourceMap Φ W hc) χ
        (R (s i)) (ω (s i))) atTop (𝓝 μ) ∧ (T.motion π).Invariant μ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually (eventually_gt_atTop 0))
  let p (i : ℕ) := orbitLaw W ν (T.motion π) (sourceMap Φ W hc) χ (R i) (ω i)
  obtain ⟨μ,s,hs,lim⟩ := CompactSpace.tendsto_subseq (fun i => p (i + N))
  have pos (i : ℕ) := hN (s i + N) (Nat.le_add_left _ _)
  have st : StrictMono (fun i => s i + N) := fun i j h => Nat.add_lt_add_right (hs h) _
  exact ⟨_,μ,st,pos,lim,invariant_limit (ω := fun i => ω (s i + N)) (source_cont Φ W hc)
    (hr.comp st.tendsto_atTop) pos lim (source_onto Φ W hc)⟩

end QINilpotent.PaperI.Moving
