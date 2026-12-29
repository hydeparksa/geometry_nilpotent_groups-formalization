module

public import QINilpotent.PaperI.OrderedPaid.Arm

/-! Equal lengths pay the whole linear error at height one. Estimating
the cubic with its two measured regular slots then gives the ordered
Hessian at every admissible height, including zero. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype α]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {κ : Type*} [Fintype κ] (b : Coordinates T κ) {p : κ → ℝ}
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (fit : ∀ k j, RayPower e (fun g r => size r (u (b.r k) g)) (i (v j)) (p k))

    {h : ℝ} (hh : 0 ≤ h)
    (raw : RawRows e (fun j => i (v j)) u)

include H list fit hν

variable (length : ∀ k, p k < 1+h)
    (active : ∀ k l r, T.T (b.e k) (b.e l) (b.e r) ≠ 0 → p k + p l + p r < 2+h)
    [FiniteDimensional ℝ U]

include hh raw length active

theorem error (j : α) : High (Square μ) (ν.map e.exp.symm)
    (observe ν σ e (1+h) ((sys.equations j).error)) := by
  have box (l : Dual ℝ U) : BoxCost 1 (sample σ (sys.R.row l)) :=
    sys.row_box H v list l fun r => ⟨1,by norm_num, raw l r⟩
  let base := Module.finBasis ℝ U
  have aff := sys.linear_paid H v hν list zero_lt_one (fun _ => le_rfl) box base j
  have a₀ := aff.higher (show (1:ℝ) ≤ 1+h by linarith)
  have f (k : κ) (j : α) : RayPower e (fun g r => size r (u (b.r k) g))
      (i (v j)) (p k / (fun _ : α => (1:ℝ)) j) := by simpa using fit k j
  have arr := cubic_paid b (list.letter sys.R.strong sys.R.P j) (sys.equations j) (ν := ν)
    (stratifiedLaw H) (fun k => arm H v sys b list f k j) zero_lt_one
    (show (1:ℝ) < 2+h by linarith) (fun k => by linarith [length k]) active
  rw [show (2:ℝ)+h-1 = 1+h by ring] at arr
  apply Paid.observe_high
  apply (a₀.add (arr.mul (1/3))).congr
  intro g ω
  simp only [Potential.error]
  ring

theorem second (j k : α)
    (middle : ∀ l r, T.T (b.e l) (b.e r) (m j) ≠ 0 → p l + p r < 1+h) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v k (letter H v j (observe ν σ e (2+h) sys.R.third)) +
        atHeight h (sys.R.source e ν σ (slot T (m j) (m k)))) := by
  let := hν
  let I := list.letter sys.R.strong sys.R.P
  have E := error H v sys hν b list fit hh raw length active j
  have f (n : κ) (j : α) : RayPower e (fun g r => size r (u (b.r n) g))
      (i (v j)) (p n / (fun _ : α => (1:ℝ)) j) := by simpa using fit n j
  have M := interior H v sys hν b list f j k (show (1:ℝ) ≤ 1+h by linarith) middle
  rw [show (1:ℝ)+h-1 = h by ring] at M
  rw [letter,letter,hessian ν σ (stratifiedLaw H) (I j) (I k)
    (sys.equations j) (sys.equations k),add_right_comm]
  rw [show (2:ℝ)+h-1 = 1+h by ring, show (1:ℝ)+h-1 = h by ring]
  exact M.add (squareCosts μ) (E.derivative (squareCosts μ) H _)

end Ordered

end QINilpotent.PaperI
