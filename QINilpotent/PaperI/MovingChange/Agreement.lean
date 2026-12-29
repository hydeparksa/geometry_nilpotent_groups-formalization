module

public import QINilpotent.PaperI.MovingChange.Compare
public import QINilpotent.PaperI.MovingChange.Limit

/-! The agreement condition in th:moving is independent of smoothing,
for any two limiting laws along the same subsequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure Hull
open scoped NNReal

universe u
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {Ω : Type u} [TopologicalSpace Ω] {T : Motion G Ω}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    (P : Split C) (Q : Split D)

namespace Samples
variable (F : Samples T e d)
variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ] [CompactSpace K] (a : T.Resolution μ σ)

variable [SecondCountableTopology Ω] [IsIsometricSMul H H]

section
variable (v : Subdivision H)
include v

/-- A finite basis makes the almost sure condition simultaneous. -/
theorem agrees_iff :
    F.Agrees P Q a ↔ ∃ U : P.Layer 0 →ₗ[ℝ] Q.Layer 0, ∀ x ∈ common P,
      Tendsto (fun n => ∫ z, F.error Q x.val (U x).val n z ∂(μ : Measure Ω))
        atTop (𝓝 0) := by
  constructor
  · rintro ⟨U,h⟩
    exact ⟨U,fun x hx => (F.error_zero_iff P Q a v x (U x)).mpr
      (h.mono fun _ hk => hk x hx)⟩
  rintro ⟨U,h⟩
  let b := Module.finBasis ℝ (common P)
  have he : ∀ᵐ k ∂σ, ∀ i, F.first P Q (a.law k) (b i).val = U (b i).val :=
    ae_all_iff.mpr fun i => (F.error_zero_iff P Q a v _ _).mp (h _ (b i).property)
  refine ⟨U,?_⟩
  filter_upwards [he] with k hk x hx
  have eq : (F.first P Q (a.law k)).comp (common P).subtype =
      U.comp (common P).subtype := b.ext hk
  exact DFunLike.congr_fun eq ⟨x,hx⟩

end

variable {Ω' : Type u} [TopologicalSpace Ω'] [CompactSpace Ω'] [SecondCountableTopology Ω']
    [MeasurableSpace Ω'] [BorelSpace Ω'] {T' : Motion G Ω'} (F' : Samples T' e d)
    {ν : ProbabilityMeasure Ω'} {K' : Type*} [TopologicalSpace K'] [MeasurableSpace K']
    [BorelSpace K'] {σ' : Measure K'} [IsProbabilityMeasure σ'] [CompactSpace K']
    (b : T'.Resolution ν σ')
    [MeasurableSpace L] [BorelSpace L] {η : Measure L} [IsAddHaarMeasure η]
    {φ : L → ℝ} {R : ℕ → ℝ} {ξ : ℕ → Ω} {ζ : ℕ → Ω'}
    {U V : ℕ → G → H} {J : ℝ}
open scoped ContDiff

theorem change_iff (v : Subdivision H)
    (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ) (nn : 0 ≤ φ) (mass : (∫ y, φ y ∂η) = 1)
    (p : ScaledLimit T η φ P R ξ μ) (q : ScaledLimit T' η φ P R ζ ν)
    (close : ∀ i g, dist (U i g) (V i g) ≤ J)
    (left : ∀ i, F.map (ξ i) = rebased (U i) 1)
    (right : ∀ i, F'.map (ζ i) = rebased (V i) 1) :
    F.Agrees P Q a ↔ F'.Agrees P Q b := by
  rw [F.agrees_iff P Q a v,F'.agrees_iff P Q b v]
  refine exists_congr fun A => forall_congr' fun x => forall_congr' fun _ => ?_
  have h := F.compare Q F' v sm co nn mass p q close left right x.val (A x).val
  constructor
  · intro l
    simpa only [sub_sub_cancel,sub_zero] using l.sub h
  · intro l
    simpa only [sub_add_cancel,zero_add] using h.add l

end Samples

end QINilpotent.PaperI.Moving
