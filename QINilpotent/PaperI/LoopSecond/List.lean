module

public import QINilpotent.PaperI.LoopSecond.Above
public import QINilpotent.PaperI.PowerList.Boxes
public import QINilpotent.PaperI.PowerReturn.Power

/-! Pure squares on a list need only the costs of nonzero pairs and the marked rows on their own letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype κ] (v : Basis κ ℝ V)
    {z : κ → U} {g : Dual ℝ U → G → Hilbert μ}
    (sys : System S e (fun j => i (v j)) z T g)
    {a : κ → ℝ} {σ : DyadicLaw G} (l : Letters σ e (fun j => i (v j)) a)
    {d u : ℝ} {c : Coordinates T ι} {p : ι → ℝ} (m : Measured σ sys.R c p)
    (hf : Boxes μ σ u sys.R.f) (hu : 0 ≤ u) (x : U)
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j < d)
    (hd : ∀ j, a j < d)
    (ray : ∀ j, ∃ w : ℝ, a j*w < d - a j ∧
      RayPower e (fun y p => size p (g ((T.T x).flip (z j)) y)) (i (v j)) w)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include H l m hf hu pair hd ray hν

omit [IsInvInvariant ν] in
theorem second_list_high :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e d (sys.R.second x)) := by
  apply High.of_powers H (squareCosts μ) v
  intro j
  obtain ⟨b,hb,hb',hs⟩ := pair_margin x (hd j) pair
  obtain ⟨w,hw,hr⟩ := ray j
  refine ⟨2,?_⟩
  rw [pow_two,mul_apply_eq_comp]
  have I := l.letter sys.R.strong sys.R.P j
  refine second_square I (sys.equations j) x ν _ (stratifiedLaw H)
    m hf hu (l.positive j) hb hb' hs ?_ hw
  rw [sys.marks,sys.rows]
  exact hr

omit [IsInvInvariant ν] in
theorem second_list_reading (j : κ) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (d-a j) (sys.R.first.map ((T.T x).flip (z j)))) := by
  have hh := second_list_high H v sys l m hf hu x pair hd ray hν
  have I := l.letter sys.R.strong sys.R.P j
  have he := second_above I (sys.equations j) x m hf hu (l.positive j) ν
    (ν.map e.exp.symm) (stratifiedLaw H) (hd j) pair
  rw [sys.marks] at he
  simpa only [sub_sub_cancel] using (hh.derivative (squareCosts μ) H (i (v j))).sub
    (squareCosts μ) he

theorem second_list_power (j k : κ) (hk : d - a j < a k) :
    RayPower e (fun y p => size p (g ((T.T x).flip (z j)) y)) (i (v k)) ((d-a j)/a k) := by
  have hh := second_list_reading H v sys l m hf hu x pair hd ray hν j
  have old := (hf.map ((T.T x).flip (z j))).cost (sys.R.first.map ((T.T x).flip (z j)))
  exact (sys.power H v l hν old (sub_pos.mpr (hd j)) (high_bounded hh) k hk).1

end QINilpotent.PaperI.Loops
