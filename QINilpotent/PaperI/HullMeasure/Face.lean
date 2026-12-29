module

public import QINilpotent.PaperI.HullMeasure.Invariant

/-! An extreme invariant probability by the minimal face argument. Continuous functions separate laws and cut out closed faces at their maxima. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]

namespace Motion
variable (T : Motion G Ω)

structure Mixture (ν ρ σ : ProbabilityMeasure Ω) : Prop where
  left : ρ ∈ T.laws ⊤
  right : σ ∈ T.laws ⊤
  blend : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧ ∀ f : C(Ω,ℝ),
    (∫ x, f x ∂(ν : Measure Ω)) =
      a * (∫ x, f x ∂(ρ : Measure Ω)) + b * ∫ x, f x ∂(σ : Measure Ω)

structure Face (A : Set (ProbabilityMeasure Ω)) : Prop where
  subset : A ⊆ T.laws ⊤
  inhabited : A.Nonempty
  closed : IsClosed A
  split : ∀ ν ∈ A, ∀ ρ σ, T.Mixture ν ρ σ → ρ ∈ A ∧ σ ∈ A

variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]

theorem minimal_face (h : (T.laws ⊤).Nonempty) :
    ∃ A, Minimal T.Face A := by
  let S := {A | T.Face A}
  have start : T.laws ⊤ ∈ S :=
    ⟨Subset.rfl,h,T.laws_closed _, fun _ _ _ _ m => ⟨m.left,m.right⟩⟩
  have chains : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ V ∈ S, ∀ A ∈ c, V ⊆ A := by
    intro c hc chain ne
    obtain ⟨A,hA⟩ := ne
    let : Nonempty c := ⟨⟨A,hA⟩⟩
    have H (U) (hu : U ∈ c) : T.Face U := hc hu
    have cl : ∀ U ∈ c, IsClosed U := fun U hu => (H U hu).closed
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hA).trans (H A hA).subset, ?_,
      isClosed_sInter cl, ?_⟩,fun _ => sInter_subset_of_mem⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (· ⊇ ·) c from chain.symm).directedOn (fun U hu => (H U hu).inhabited)
        (fun U hu => (cl U hu).isCompact) cl
    · intro ν hν ρ σ m
      have hh (U) (hu : U ∈ c) := (H U hu).split ν (mem_sInter.mp hν U hu) ρ σ m
      exact ⟨mem_sInter.mpr fun U hu => (hh U hu).1,
        mem_sInter.mpr fun U hu => (hh U hu).2⟩
  obtain ⟨A,-,hA⟩ := zorn_superset_nonempty S chains _ start
  exact ⟨A,hA⟩

omit [T2Space Ω] [SecondCountableTopology Ω] in
theorem slice {A : Set (ProbabilityMeasure Ω)} (hA : T.Face A)
    (f : C(Ω,ℝ)) {c : ℝ} (h : ∀ ν ∈ A, (∫ x, f x ∂(ν : Measure Ω)) ≤ c)
    (hc : ∃ ν ∈ A, (∫ x, f x ∂(ν : Measure Ω)) = c) :
    T.Face {ν ∈ A | (∫ x, f x ∂(ν : Measure Ω)) = c} := by
  obtain ⟨ν,hν,hf⟩ := hc
  refine ⟨fun _ h => hA.subset h.1, ⟨ν,hν,hf⟩,
    hA.closed.inter (isClosed_eq (ProbabilityMeasure.continuous_integral_of_compactSpace f)
      continuous_const), ?_⟩
  rintro τ ⟨hτ,ht⟩ ρ σ m
  obtain ⟨hr,hs⟩ := hA.split τ hτ ρ σ m
  obtain ⟨a,b,ha,hb,hab,he⟩ := m.blend
  have e := (he f).symm.trans ht
  have ea := mul_le_mul_of_nonneg_left (h ρ hr) ha.le
  have eb := mul_le_mul_of_nonneg_left (h σ hs) hb.le
  have ec := congrArg (· * c) hab
  refine ⟨⟨hr,mul_left_cancel₀ ha.ne' ?_⟩,⟨hs,mul_left_cancel₀ hb.ne' ?_⟩⟩ <;> linarith

theorem extreme (h : (T.laws ⊤).Nonempty) :
    ∃ ν ∈ T.laws ⊤, ∀ ρ σ, T.Mixture ν ρ σ → ν = ρ := by
  obtain ⟨A,hm⟩ := T.minimal_face h
  obtain ⟨ν,hν⟩ := hm.1.inhabited
  refine ⟨ν,hm.1.subset hν,fun ρ σ m => ?_⟩
  have hρ := (hm.1.split ν hν ρ σ m).1
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let I := fun τ : ProbabilityMeasure Ω => ∫ x, f x ∂(τ : Measure Ω)
  obtain ⟨τ,hτ,ht⟩ := hm.1.closed.isCompact.exists_isMaxOn hm.1.inhabited
    (ProbabilityMeasure.continuous_integral_of_compactSpace f).continuousOn
  have hs : T.Face {ξ ∈ A | I ξ = I τ} :=
    T.slice hm.1 f.toContinuousMap (fun _ hx => ht hx) ⟨τ,hτ,rfl⟩
  have eq := hm.2 hs (fun _ h => h.1)
  exact (eq hν).2.trans (eq hρ).2.symm

end Motion

end QINilpotent.PaperI.Hull
