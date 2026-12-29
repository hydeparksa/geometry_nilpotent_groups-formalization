module

public import QINilpotent.PaperI.UpperTwo.First

/-! Both pure squares have a strict gain because the long marking annihilates the smaller residual space. -/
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
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    (sys : Comparison S e (fun j => i (v j)) m T τ u)
    (h : Two A e u (fun j => i (v j)) m τ M N q)
    (list : Letters σ e (fun j => i (v j)) (lengths q))
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U]
include H sys h list hν

omit hν [ν.IsInvInvariant] [BorelSpace L] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ U] in
theorem Two.fresh (j : Bool) : High (Square μ) (ν.map e.exp.symm)
    (letter H v j (atHeight (height q-lengths q j) (sys.R.source e ν σ (τ.flip (m j))))) := by
  cases j
  · have hm : τ.flip (m false) ∈ M.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr (fun x hx => h.mark x hx)
    exact Ordered.fresh H v sys.toSystem list ν _ (h.long _ hm) (by
      rw [lengths,height]
      linarith [h.up])
  exact Ordered.fresh H v sys.toSystem list ν _ (h.raw _ _) (by
    rw [lengths,height]
    linarith [h.up])

theorem Two.squares : High (Square μ) (ν.map e.exp.symm)
    (observe ν σ e (height q) sys.R.third) := by
  let := hν
  apply High.of_powers H (squareCosts μ) v
  intro j
  refine ⟨2,?_⟩
  have E := (h.first H v sys list hν j).derivative (squareCosts μ) H (i (v j))
  rw [map_sub] at E
  rw [pow_two,mul_apply_eq_comp]
  simpa only [sub_add_cancel] using E.add (squareCosts μ) (h.fresh H v sys j (list := list))

theorem Two.read (j : Bool) : High (Square μ) (ν.map e.exp.symm)
    (atHeight (height q-lengths q j) (sys.R.source e ν σ (τ.flip (m j)))) := by
  let := hν
  have p := (h.squares H v sys list hν).derivative (squareCosts μ) H (i (v j))
  simpa only [sub_sub_cancel] using p.sub (squareCosts μ) (h.first H v sys list hν j)

end QINilpotent.PaperI.Upper
