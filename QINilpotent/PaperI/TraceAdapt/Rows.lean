module

public import QINilpotent.PaperI.TraceCloser.Theorem
public import QINilpotent.PaperI.KernelRank.Sum

/-! Express the projected measured part in the prescribed spanning family. The coefficients can be chosen to annihilate the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

open Transport
namespace Plan
variable (A : Plan E B κ)

theorem adapted_rows :
    ∃ r : κ → Dual ℝ U, (∀ j, r j ∈ T.common.dualAnnihilator) ∧
      ∀ x, ∑ j, r j x • A.m j = Transport.inward B (kept f x) := by
  classical
  let b := Pi.basisFun ℝ κ
  let P := b.constr ℝ A.m
  have hp (j) : P (b j) = A.m j := b.constr_basis ℝ _ _
  have hx : B ≤ P.range := by
    refine A.marks_span.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact ⟨b j,hp j⟩
  obtain ⟨R,hR⟩ := Kernels.lift_range P
  let M := (Transport.inward B).comp (kept f)
  refine ⟨fun j => (b.coord j).comp (R.comp M),?_,?_⟩
  · intro j
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x h
    simp only [LinearMap.comp_apply,M,kept_kills f h,map_zero]
  intro x
  have he := congrArg P (b.sum_repr (R (M x)))
  rw [hR (M x) (hx (inward_mem B _))] at he
  simpa only [_root_.map_sum,map_smul,hp,LinearMap.comp_apply,Basis.coord_apply] using! he

end Plan

end QINilpotent.PaperI.Traces
