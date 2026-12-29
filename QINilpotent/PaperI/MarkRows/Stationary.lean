module

public import QINilpotent.PaperI.MarkRows.Mean

/-! An invariant expectation kills action derivatives. For an ergodic action, zero mean is orthogonality to the fixed space. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} {U : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {p : Values U (Hilbert μ)} {x : Ω → U}
variable {G : Type*} [Group G] {S : Action G (Hilbert μ)}

structure Stationary (S : Action G (Hilbert μ)) : Prop where
  fixed : ∀ g, S.T g (ones μ) = ones μ
  ergodic : ∀ x ∈ (Space.fixed S ⊤).W, ∃ t : ℝ, x = t • ones μ

theorem Stationary.centred (hS : Stationary S) (h : Realises p x)
    (hx : (∫ ω, x ω ∂μ) = 0) : Centred S p := by
  intro f
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  obtain ⟨t,rfl⟩ := hS.ergodic z hz
  rw [real_inner_smul_left,← h.row_mean,hx,map_zero,mul_zero]

theorem Stationary.mean_zero (hS : Stationary S) (h : Realises p x)
    (hx : Centred S p) : (∫ ω, x ω ∂μ) = 0 := by
  apply h.mean_zero
  intro f
  exact (Submodule.mem_orthogonal _ _).mp (hx f) _
    ((Space.mem_fixed _ _).mpr (fun g _ => hS.fixed g))

variable {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] {e : ExpChart G L} {a : L}

theorem Stationary.derivative (hS : Stationary S) {b z : Hilbert μ}
    (hd : S.HasD e a b z) : ⟪ones μ,z⟫ = 0 := by
  have hh : S.HasD e a (ones μ) 0 := by
    unfold Action.HasD
    simp_rw [hS.fixed]
    exact hasDerivAt_const _ _
  have he := hh.skew hd
  rwa [inner_zero_left,eq_comm,neg_eq_zero] at he

theorem Stationary.derivative_mean (hS : Stationary S) (h : Realises p x)
    {q : Values U (Hilbert μ)} (hd : ∀ f, S.HasD e a (q f) (p f)) :
    (∫ ω, x ω ∂μ) = 0 :=
  h.mean_zero fun f => hS.derivative (hd f)

end QINilpotent.PaperI.Mark
