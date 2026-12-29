module

public import QINilpotent.PaperI.UpperTerms.Equation
public import QINilpotent.PaperI.OrderedReader.Arms

/-! Input for the two passive letters. The length exponents are one and q, and the common height is (1 + 3q)/2. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {m : Bool → U} {X : Bool → L}
    {M N : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U} {q : ℝ}

structure Two (A : Diagonal T ι) (e : ExpChart G L) (u : Dual ℝ U → G → Hilbert μ)
    (X : Bool → L) (m : Bool → U) (τ : U →ₗ[ℝ] Dual ℝ U) (M N : Submodule ℝ U)
    (q : ℝ) : Prop where
  low : 8/9 < q
  up : q < 1
  le : M ≤ N
  orthogonal : M ≤ orth τ N
  mark : ∀ x ∈ M, τ x (m false) = 0
  passive : ∀ j, m j ∈ T.first
  raw : RawRows e X u
  long : ∀ l ∈ M.dualAnnihilator, Ray e u (X false) l (2*q-1)
  short : ∀ l ∈ N.dualAnnihilator, Ray e u (X true) l (2*q-1)
  visible : ∀ i j, Ray e u (X j) (A.coordinates.r i) (passiveCost i)

namespace Two
variable (h : Two A e u X m τ M N q)
include h

theorem lengths_le (j : Bool) : lengths q j ≤ 1 := by cases j; exact le_rfl; exact h.up.le

theorem pos (j : Bool) : 0 < lengths q j := by cases j <;> rw [lengths] <;> linarith [h.low]

theorem outside_first (l : Dual ℝ U) (j : Bool) :
    Ray e u (X j) (l.comp (outside M)) (q / lengths q j) := by
  cases j
  · rw [lengths,div_one]
    exact (h.long _ ((Submodule.mem_dualAnnihilator _).mpr
      (fun x hx => by rw [LinearMap.comp_apply,outside_kill hx,map_zero]))).raise (by linarith [h.up])
  rw [lengths,div_self (show q ≠ 0 by linarith [h.low])]
  exact h.raw _ _

theorem outside_second (l : Dual ℝ U) (j : Bool) :
    Ray e u (X j) (l.comp (outside N)) ((2*q-1) / lengths q j) := by
  have hn : l.comp (outside N) ∈ N.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun x hx => by
      rw [LinearMap.comp_apply,outside_kill hx,map_zero]
  have r : Ray e u (X j) (l.comp (outside N)) (2*q-1) := by
    cases j
    · exact h.long _ (Submodule.dualAnnihilator_anti h.le hn)
    exact h.short _ hn
  exact r.raise (le_div_self (by linarith [h.low]) (h.pos j) (h.lengths_le j))

end Two

end QINilpotent.PaperI.Upper
