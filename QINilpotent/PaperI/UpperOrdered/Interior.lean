module

public import QINilpotent.PaperI.UpperOrdered.Shift

/-! The ordered area uses one regular reading. This works for every second letter, including the clock. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Dual ℝ U → G → Hilbert μ} {X : Axis ι κ Λ → L}
    {P : Plan A τ κ Λ} {δ q d s : ℝ} {S : Action G (Hilbert μ)}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ]
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {σ : DyadicLaw G} (sys : Comparison S e (fun j => i (v j)) P.mark T τ u)
    (raw : RawRows e (fun j => i (v j)) u)
    (list : Letters σ e (fun j => i (v j)) (scale δ q))
    (W : Trial P (infima e (fun j => i (v j)) u) δ q d)
variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [SFinite ν] [FiniteDimensional ℝ U]
include H sys raw list W hν

noncomputable def costs {ι : Type} (a b : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => a) (fun _ => b)

omit H sys raw list W hν [FiniteDimensional ℝ U] in
theorem diagonal_pair (A : Diagonal T ι) (x : U) {a b : ℝ} (le : a ≤ b)
    (j k : ι ⊕ ι) (ne : T.T (A.coordinates.e j) (A.coordinates.e k) x ≠ 0) :
    costs a b j + costs a b k ≤ a+b := by
  rcases j with j|j
  · rcases k with k|k
    · exact add_le_add_right le a
    exact le_rfl
  exact (ne (T.mem_first.mp (A.s_mem j) _ _)).elim

omit H sys hν [FiniteDimensional ℝ U] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [Fintype κ] [Fintype Λ] [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace L] [BorelSpace L] in
theorem Trial.fit (k : ι ⊕ ι) (j : Axis ι κ Λ) :
    Ray e u (i (v j)) (A.coordinates.r k) (costs W.u W.v k / scale δ q j) := by
  rcases k with k|k
  · exact of_below v raw list (W.regular k) j
  exact of_below v raw list (W.passive k) j

theorem Trial.hessian (j : Option ι) (k : Axis ι κ Λ) (le : scale δ q k ≤ d-1) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v k (letter H v (.space j) (observe ν σ e d sys.R.third)) +
       atHeight (d-1-scale δ q k)
        (sys.R.source e ν σ (slot T (P.mark (.space j)) (P.mark k)))) := by
  let := hν
  let I := list.letter sys.R.strong sys.R.P
  have E := W.error_derivative H v sys raw list hν j k le
  have M := Ordered.interior H v sys.toSystem hν A.coordinates (p := costs W.u W.v)
    list (W.fit v raw list) (.space j) k le
    (fun l n h => (diagonal_pair A _ W.uv l n h).trans_lt W.ordered)
  rw [letter,letter,Powers.hessian ν σ (stratifiedLaw H) (I (.space j)) (I k)
    (sys.equations (.space j)) (sys.equations k),scale,add_right_comm]
  exact M.add (squareCosts μ) E

end QINilpotent.PaperI.Upper
