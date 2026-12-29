module

public import QINilpotent.PaperI.MovingBelow.Component
public import QINilpotent.PaperI.MovingObserve.Limit

/-! The lower limit is the expectation, over ergodic components, of the product of first-layer coordinates. -/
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
    [IsHaarMeasure ν] [IsInvInvariant ν] [IsMulRightInvariant ν]

variable (φ : Mollifier W.e ν) {l : ℕ} (p : Fin l → Dual ℝ (letters Q)) (X : Fin l → letters Q)

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
    (inv : (T.motion π).Invariant μ)
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ]
    (D₀ : (T.motion π).Resolution μ σ)

open Radii

include inv D₀

theorem lower_limit {a : ℕ} (ha : 0 < a) :
    Tendsto (fun j => ∫ ω, observable Φ W hc T π ν φ.test p X (low a j) ω ∂(μ : Measure Ω))
      atTop (𝓝 (∫ k, ∏ i, p i (block Φ T π (D₀.law k) (X i)) ∂σ)) := by
  let f (j : ℕ) := observable Φ W hc T π ν φ.test p X (low a j)
  have pos (j : ℕ) (i : Fin l) := zero_lt_one.trans_le (low_one a j i)
  have cf (j : ℕ) : Continuous (f j) := observable_cont Φ W hc T π ν φ.test p X _ (pos j)
  let F (j : ℕ) (k : K) := ∫ ω, f j ω ∂(D₀.law k : Measure Ω)
  have c (j : ℕ) : Continuous (F j) :=
    (ProbabilityMeasure.continuous_integral_of_compactSpace
      (⟨f j,cf j⟩ : C(Ω,ℝ))).comp D₀.cont
  have he (j : ℕ) : (∫ ω, f j ω ∂(μ : Measure Ω)) = ∫ k, F j k ∂σ :=
    D₀.formula ⟨_,cf j⟩
  obtain ⟨B,hB⟩ := observable_bound Φ W hc T π ν φ.test p X inv
  change Tendsto (fun j => ∫ ω, f j ω ∂(μ : Measure Ω)) _ _
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun j => (c j).aestronglyMeasurable) (integrable_const _) ?_
    (D₀.erg.mono fun k h => component_product Φ W hc T π ν φ p X (D₀.inv k) h ha)
  intro j
  refine ae_of_all _ fun k => ?_
  unfold F
  refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ,mul_one])
  exact ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hB _ (pos j) ω)

end QINilpotent.PaperI.Moving
