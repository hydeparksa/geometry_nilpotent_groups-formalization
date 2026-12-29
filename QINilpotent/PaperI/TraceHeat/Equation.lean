module

public import QINilpotent.PaperI.TraceGrowth.Anchor

/-! The same pair of equations will be used with a positive loss and at the endpoint without loss. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {κ : Type*} [Fintype κ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [MeasurableSpace L]
    {w : Option κ → L} {m : κ → U}


noncomputable def weights {κ : Type*} : Option κ → ℝ
  | none => 2
  | some _ => 1

omit [Fintype κ] in
theorem weights_positive (j : Option κ) : 0 < weights j := by cases j <;> norm_num [weights]
omit [Fintype κ] in
theorem weights_le (j : Option κ) : weights j ≤ 2 := by cases j <;> norm_num [weights]

def clock (κ : Type*) [Fintype κ] : Heat.Letters (Option κ) where
  weight j := j.elim 2 (fun _ => 1)
  positive j := by cases j <;> exact Nat.succ_pos _
  unit := 1
  unit_pos := one_pos
  space := Finset.univ.map ⟨some,Option.some_injective κ⟩
  clock := some none
  spatial := by rintro j hj; obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj; rfl
  temporal := by intro j h; cases h; rfl

structure Equation (law : smoothLaw e) (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (w : Option κ → L) (R : Potential S T)
    (m : κ → U) (l : Dual ℝ U) (s : ℝ) : Prop where
  spatial : ∀ j k, High (Square μ) (ν.map e.exp.symm)
    (Estimates.D law (w (some k)) (Estimates.D law (w (some j)) (observe ν σ e (2+s) R.third)) +
      observe ν σ e s (R.first.map ((T.T (m j)).flip (m k))))
  temporal : High (Square μ) (ν.map e.exp.symm)
    (Estimates.D law (w none) (observe ν σ e (2+s) R.third) - observe ν σ e s (R.first.map l))

structure Gains (e : ExpChart G L) (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (R : Potential S T) (B : Submodule ℝ U)
    (l : Dual ℝ U) (s : ℝ) : Prop where
  potential : High (Square μ) (ν.map e.exp.symm) (observe ν σ e (2+s) R.third)
  rows : ∀ k ∈ mixed T B, High (Square μ) (ν.map e.exp.symm)
    (observe ν σ e s (R.first.map k))
  time : High (Square μ) (ν.map e.exp.symm) (observe ν σ e s (R.first.map l))

end QINilpotent.PaperI.Traces
