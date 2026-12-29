module

public import QINilpotent.PaperI.EstimateMonic.Theorem
public import QINilpotent.PaperI.AuditUniform.Theorem

/-! Paper I §3, the exterior norm formulation for arbitrary random pairings. A compact test of low cancellation may have no finite moments. Only cancellation tests enter the estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.WeakTests
open Module Set
open Scaling Filter Topology MeasureTheory PaperII PaperII.Weak Metric
open QINilpotent.PaperI.Estimates.Uniform
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {q : Bool}

/-- The order of variables makes the pairing literally linear, sample by sample. -/
abbrev Samples (e : ExpChart G L) (Ω : Type*) :=
  Kernel e →ₗ[ℝ] (ℕ → Ω → ℝ)

def Good (μ : Measure Ω) (q : Bool) (ν : Measure L) (u : Samples e Ω) :=
  ∃ m, Outside μ q ν m u

variable {u v : Samples e Ω} {m n : ℕ}

omit [MeasurableSpace L] in
theorem pairing (μ : Measure Ω) (u : Samples e Ω) : Pairing μ u where
  scale := by
    intro φ r n
    exact Eventually.of_forall fun o => by rw [map_smul]; rfl
  residual := by
    intro φ r f z n
    exact Eventually.of_forall fun o => by
      simp only [map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem outside_mono (h : Outside μ q ν m u) (le : m ≤ n) : Outside μ q ν n u := by
  intro K hK
  obtain ⟨b,D,hD,r⟩ := h K hK
  exact ⟨b,D,hD,fun φ k c s => r φ k (c.mono le) s⟩

theorem Good.zero (μ : Measure Ω) (q : Bool) (ν : Measure L) :
    Good μ q ν (0 : Samples e Ω) := by
  refine ⟨0,fun _ _ => ⟨0,_,Allowance.const 0 le_rfl,fun _ _ _ _ => ?_⟩⟩
  refine ⟨fun _ _ _ => by simp,?_⟩
  intro s _ p _ _
  have hz : squareNorm s (0 : ℕ → Ω → ℝ) = 0 := by ext; simp [squareNorm]
  simp [hz]

variable [IsProbabilityMeasure μ]

theorem Good.add (h : Good μ q ν u) (k : Good μ q ν v) : Good μ q ν (u+v) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,k⟩ := k
  refine ⟨max m n,fun K hK => ?_⟩
  obtain ⟨b,D,hD,p⟩ := h K hK
  obtain ⟨c,E,hE,r⟩ := k K hK
  refine ⟨max b c,_,hD.add hE,fun φ hs hc ha => ?_⟩
  exact (p φ hs (hc.mono (le_max_left _ _)) (ha.mono (le_max_left _ _) le_rfl)).add
    (r φ hs (hc.mono (le_max_right _ _)) (ha.mono (le_max_right _ _) le_rfl))

theorem Good.smul (h : Good μ q ν u) (r : ℝ) : Good μ q ν (r • u) := by
  obtain ⟨m,h⟩ := h
  refine ⟨m,fun K hK => ?_⟩
  obtain ⟨b,D,hD,p⟩ := h K hK
  have hp : 0 < |r|+1 := by positivity
  refine ⟨b,_,hD.scale hp.le,fun φ hs hc ha => ?_⟩
  change Control μ q _ (r • u φ)
  rw [← map_smul]
  exact p.bound (pairing μ u) (hs.smul r) (hc.smul r) hp
    ((ha.smul r).mono le_rfl (by rw [mul_one]; linarith))

def space (e : ExpChart G L) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : Bool) (ν : Measure L) : Submodule ℝ (Samples e Ω) where
  carrier := {u | Good μ q ν u}
  zero_mem' := Good.zero _ _ _
  add_mem' h k := Good.add h k
  smul_mem' r _ h := Good.smul h r

end QINilpotent.PaperI.Estimates.WeakTests
