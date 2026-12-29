module

public import QINilpotent.PaperI.OrderedLocal.System

/-! Paper I §13, eq:pure. Retain a single original lift and the other
passive lines, including a separate letter for the definite form. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*}
open Traces Scaling Transport
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L}
    {H : Stratified e δ i c} {v : Basis α ℝ V}

abbrev Rest (r : ι) := {j : ι // j ≠ r}

structure PureList (r : ι) (α : Type*) where
  x : α
  p : Rest r → α
  y : α
  cover : ∀ a, a = x ∨ a = y ∨ ∃ j, a = p j

def PureList.mark {r : ι} (F : Transport.Frame T ι) (A : PureList r α)
    (m : α → U) : Prop :=
  m A.x = F.e r ∧ m A.y = F.d ∧ ∀ j, m (A.p j) = square F j

noncomputable def coefficient (F : Transport.Frame T ι) {r : ι} (h j : Rest r) :=
  T.T (F.e h) (F.e j) (F.e r)

structure Pure (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (F : Transport.Frame T ι) {r : ι} (A : PureList r α)
    (u K : Rest r → Family e μ) : Prop where
  original : ∀ h, High (Square μ) ν
    (letter H v A.x (K h) - ∑ j, coefficient F h j • u j)
  projection : ∀ h, High (Square μ) ν (letter H v (A.p h) (K h) - u h)
  separate : ∀ j h, j ≠ h → High (Square μ) ν (letter H v (A.p j) (K h))
  unit : ∀ h, High (Square μ) ν (letter H v A.y (K h) - u h)

variable {r : ι} {A : PureList r α} {u K : Rest r → Family e μ}

namespace Pure

def grade (r : ι) : Rest r ⊕ Rest r → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

def reg {r : ι} (j : Rest r) : Rest r ⊕ Rest r := .inl j
def pot {r : ι} (j : Rest r) : Rest r ⊕ Rest r := .inr j

end Pure

end Ordered

end QINilpotent.PaperI
