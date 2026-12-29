module

public import QINilpotent.PaperI.OrderedPure.Symbol
public import QINilpotent.PaperI.OrderedDiagonal.Section

/-! Isolate one coefficient after commuting a distinguished derivative
past the original and the unit letter. A nonzero coefficient would
produce a high estimate forbidden by the regular-row exclusion. -/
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
variable {r : ι} {A : PureList r α} {u K : Rest r → Family e μ}

namespace Pure

variable (h : Pure H v ν F A u K)
include h

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]

theorem mixed (j l : Rest r) (ne : j ≠ l) :
    u l ∈ torsion (squareCosts μ) H ν (i (v (A.p j))) := by
  apply (torsion_congr ν (squareCosts μ) H (h.unit l)).mp
  exact torsion_derivative ν (squareCosts μ) H
    (torsion_of_derivative ν (squareCosts μ) H (h.separate j l ne)) _

theorem isolate (j l : Rest r) (ne : j ≠ l) (nonzero : coefficient F l j ≠ 0) :
    u j ∈ torsion (squareCosts μ) H ν (i (v (A.p j))) := by
  let M : Submodule ℝ (Family e μ) := torsion (squareCosts μ) H ν (i (v (A.p j)))
  have total : (∑ k, coefficient F l k • u k) ∈ M := by
    apply (torsion_congr ν (squareCosts μ) H (h.original l)).mp
    exact torsion_derivative ν (squareCosts μ) H
      (torsion_of_derivative ν (squareCosts μ) H (h.separate j l ne)) _
  have rest : (∑ k ∈ Finset.univ.erase j, coefficient F l k • u k) ∈ M :=
    M.sum_mem fun k hk => M.smul_mem _ (h.mixed j k (Ne.symm (Finset.mem_erase.mp hk).1))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at total
  have one := M.sub_mem total rest
  rw [add_sub_cancel_left] at one
  simpa only [smul_smul,inv_mul_cancel₀ nonzero,one_smul] using
    M.smul_mem (coefficient F l j)⁻¹ one

variable [Finite α]

theorem distinct (exclude : ∀ j, ¬ High (Square μ) ν (u j)) (l j : Rest r) (ne : l ≠ j) :
    coefficient F l j = 0 := by
  by_contra ht
  apply exclude j
  apply h.regular
  intro k
  by_cases hk : k = j
  · subst k
    exact h.isolate j l (Ne.symm ne) ht
  exact h.mixed k j hk

end Pure

end Ordered

end QINilpotent.PaperI
