module

public import QINilpotent.PaperI.HullPatch.Smooth

/-! The parameter space of local formulae is a finite disjoint union of compact products. It simultaneously records values and velocities. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

structure Atlas (L M : Type*) [NormedAddCommGroup L] [NormedAddCommGroup M] where
  count : ℕ
  radius : ℝ
  pos : 0 < radius
  labels : Set (L × M)
  compact : IsCompact labels

namespace Atlas
variable (A : Atlas L M)

abbrev params (i : Fin (A.count + 1)) := {p : Fin i.val → L × M | ∀ j, p j ∈ A.labels}

abbrev Param := Σ i : Fin (A.count + 1), ↥(A.params i)

instance compact_params (i : Fin (A.count + 1)) : CompactSpace ↥(A.params i) :=
  isCompact_iff_compactSpace.mp (isCompact_pi_infinite fun _ => A.compact)

omit [NormedSpace ℝ L] [FiniteDimensional ℝ L] [NormedSpace ℝ M] in
theorem compact_param : CompactSpace A.Param := by unfold Param; infer_instance

variable {A}
noncomputable def value (e : ExpChart G L) (d : ExpChart H M) (p : A.Param) : L → M :=
  centred e d p.2.val

noncomputable def offset (e : ExpChart G L) (d : ExpChart H M) (p : A.Param) : M :=
  chart e d p.2.val 0

def Fits (A : Atlas L M) (e : ExpChart G L) (d : ExpChart H M) (f : G → H) :=
  ∀ x : G, ∃ p : A.Param, ∀ t : L, ‖t‖ ≤ A.radius →
    d.exp.symm ((f x)⁻¹ * f (x * e.exp t)) = value e d p t

variable (law : smoothLaw e) (out : smoothLaw d)

theorem value_zero (e : ExpChart G L) (d : ExpChart H M) (p : A.Param) :
    value e d p 0 = 0 := centred_zero _ _ _

include law out

theorem smooth (p : A.Param) : ContDiff ℝ ∞ (value e d p) := centred_slice law out _

theorem cont_offset : Continuous (offset e d (A := A)) := by
  apply continuous_sigma
  intro i
  have hc : Continuous (fun p : ↥(A.params i) => (p.val,(0:L))) :=
    continuous_subtypeVal.prodMk continuous_const
  have h := (chart_smooth (n := i.val) law out).continuous.comp hc
  exact h

theorem cont_value (t : L) : Continuous (fun p : A.Param => value e d p t) := by
  apply continuous_sigma
  intro i
  have hc : Continuous (fun p : ↥(A.params i) => (p.val,t)) :=
    continuous_subtypeVal.prodMk continuous_const
  have h := (centred_smooth (n := i.val) law out).continuous.comp hc
  exact h

theorem cont_derivative : Continuous (fun p : A.Param => fderiv ℝ (value e d p) 0) := by
  apply continuous_sigma
  intro i
  have h := (centred_derivative (n := i.val) law out).comp
    (continuous_subtypeVal (p := fun p : Fin i.val → L × M => ∀ j, p j ∈ A.labels))
  exact h

end Atlas

end QINilpotent.PaperI.Hull
