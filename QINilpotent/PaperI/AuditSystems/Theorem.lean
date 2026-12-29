module

public import QINilpotent.PaperI.AuditSystems.Horizontal

/-! Paper I §3, le:char and le:monic in the exterior convention. No square integrability is presumed on arbitrary tests. The bounds have a common finite cancellation order for all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.WeakTests
open Module Set
open Scaling Filter Topology MeasureTheory Measure PaperII PaperII.Weak Metric
open QINilpotent.PaperI.Estimates.Uniform
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

open FiniteType ComplexPair

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {ι κ : Type*} (H : Stratified e δ i c)

noncomputable def operators (Ω : Type*) (H : Stratified e δ i c) (z : ι → V)
    (j : ι) : End ℂ (ComplexPair (Samples e Ω)) :=
  ComplexPair.extend (op Ω (stratifiedLaw H) (i (z j)))

variable [FiniteDimensional ℝ L]

theorem nested_stratum (Ω : Type*) (z : ι → V) (n : ℕ) (w : Fin (n+1) → ι) :
    ∃ x ∈ stratum e i n,
      nested (operators Ω H z) n w = ComplexPair.extend (op Ω (stratifiedLaw H) x) := by
  induction n with
  | zero => exact ⟨_,mem_first_stratum _ _ (z (w 0)),rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,eq⟩ := ih (Fin.tail w)
    exact ⟨_,mem_next_stratum (z (w 0)) hx,by
      rw [nested,eq,op_bracket H,extend_sub,extend_mul,extend_mul]
      rfl⟩

theorem operators_step (Ω : Type*) (z : ι → V) : central (operators Ω H z) c := by
  intro j w
  apply sub_eq_zero.mp
  rw [← nested_cons]
  obtain ⟨x,hx,eq⟩ := nested_stratum H Ω z _ (Fin.cons j w)
  rw [H.higher_zero (Nat.le_succ _),Submodule.mem_bot] at hx
  rw [eq,hx,map_zero,extend_zero]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {q : Bool}

def complex (e : ExpChart G L) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q : Bool) (ν : Measure L) : Submodule ℂ (ComplexPair (Samples e Ω)) where
  carrier := {u | ∀ z, Good μ q ν (u.part z)}
  zero_mem' := fun _ => Good.zero _ _ _
  add_mem' h k := fun z => Good.add (h z) (k z)
  smul_mem' r _ h := fun z => h (z*r)

theorem stable (z : ι → V) :
    Stable (operators Ω H z) (complex e μ q ν) := by
  intro j x h t
  exact Good.derivative H (h t) _

theorem saturated (v : Basis ι ℝ V) :
    Saturated (operators Ω H v) (complex e μ q ν) := by
  intro x h z
  exact Good.of_generators H v fun j => h j z

variable [Finite ι] [Finite κ] {a : ι → ℕ} {b : κ → ℕ} {S : Set (Row ι κ)}

theorem character (v : Basis ι ℝ V) (ha : ∀ j, 0 < a j) (hom : Graded a b S)
    (test : injectiveSymbols S) {f : κ → ComplexPair (Samples e Ω)}
    (h : ∀ r ∈ S, evaluate (operators Ω H v) f r ∈ complex e μ q ν) :
    ∀ j, f j ∈ complex e μ q ν :=
  character_criterion ha hom test (operators_step H Ω v) (stable H v) (saturated H v) h

theorem monic (v : Basis ι ℝ V) {J : Set ι} {d : ℕ} {r : Row ι κ}
    {f : κ → ComplexPair (Samples e Ω)} (ha : ∀ j, 0 < a j) (hom : Graded a b S)
    (test : Restricted J S) (hr : (grading a b).pure d r)
    (h : ∀ R ∈ S, evaluate (operators Ω H v) f R ∈ complex e μ q ν)
    (powers : ∀ j ∈ J, ∃ k : ℕ, (operators Ω H v j ^ k)
      (evaluate (operators Ω H v) f r) ∈ complex e μ q ν) :
    evaluate (operators Ω H v) f r ∈ complex e μ q ν :=
  eliminate ha hom test hr (operators_step H Ω v) (stable H v) (saturated H v) h powers

end QINilpotent.PaperI.Estimates.WeakTests
