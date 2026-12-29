module

public import QINilpotent.PaperI.ExampleLaw.Inverse

/-! For a sequence of bounded displacement fields whose derivatives sum to the velocity error, the cut primitive and second coefficient are computed by finite sums. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {T : System μ} {P : Family T}

structure Expansion (P : Family T) where
  d : ℕ → Dual ℝ Plane → Hilbert μ
  p : ℕ → V → Dual ℝ Plane → Hilbert μ
  diff : ∀ i v l, T.S.HasD e v (d i l) (p i v l)
  tends : ∀ v l, Tendsto (fun n => ∑ i ∈ Finset.range n, p i v l) atTop (𝓝 (P.error v l))

namespace Expansion
variable (A : Expansion P)

noncomputable def total (n : ℕ) (l : Dual ℝ Plane) := ∑ i ∈ Finset.range n, A.d i l
noncomputable def velocity (n : ℕ) (v : V) (l : Dual ℝ Plane) := ∑ i ∈ Finset.range n, A.p i v l

theorem derivative (n : ℕ) (v : V) (l : Dual ℝ Plane) :
    T.S.HasD e v (A.total n l) (A.velocity n v l) := by
  induction n with
  | zero =>
    simp only [total,velocity,Finset.range_zero,Finset.sum_empty]
    exact Action.HasD.zero _
  | succ n ih =>
    rw [total,velocity,Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add (A.diff n v l)

include A in
theorem identity : P.Identity :=
  P.identity_of_derivatives fun v l =>
    ⟨fun n => A.total n l,fun n => A.velocity n v l,fun n => A.derivative n v l,A.tends v l⟩

include A in
theorem marked : P.F.Marked e T.S P.θ := P.marked A.identity

variable {M : Space T.S} {z : Values Plane (Hilbert μ)}
    (h : T.Covered M) (hz : Plain e M ((initial e T.S e P.θ).original O) z)

include h hz in
theorem primitive (l : Dual ℝ Plane) :
    Tendsto (fun n => M.P (A.total n l)) atTop (𝓝 (z l)) :=
  h.tendsto (a := fun v => P.error v l) (hz l).1
    (fun v => by rw [← P.original A.identity]; exact (hz l).2 v)
    (fun n v => A.derivative n v l) (fun v => A.tends v l)

include hz A in
theorem horizontal (v : V) (hv : v.2 = 0) :
    marking ((initial e T.S e P.θ).B O) O.γ z ((initial e T.S e P.θ).original O) v =
      ⟪z π₁,P.error v π₂⟫ := by
  rw [marking_apply,P.second v hv,P.original A.identity,Heis.pairing,zero_add,smul_eq_mul]
  have eq := ((hz π₁).2 v).skew ((hz π₂).2 v)
  rw [M.symm,M.eq (hz π₂).1,← M.symm,M.eq (hz π₁).1,P.original A.identity,
    real_inner_comm (z π₂) _] at eq
  rw [eq]
  ring

include h hz in
theorem formula (v : V) (hv : v.2 = 0) :
    Tendsto (fun n => ⟪M.P (A.total n π₁),A.velocity n v π₂⟫) atTop
      (𝓝 (marking ((initial e T.S e P.θ).B O) O.γ z ((initial e T.S e P.θ).original O) v)) := by
  rw [A.horizontal hz _ hv]
  exact (A.primitive h hz _).inner (A.tends _ _)

end Expansion


end QINilpotent.PaperI.Examples.Heis
