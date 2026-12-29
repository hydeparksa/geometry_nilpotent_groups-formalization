module

public import QINilpotent.PaperI.PowerMeasured.Half

/-! The joint equation gives high tests for the first coordinates and physical powers on every letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U Z ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {X : ι → L} {x : ι → U}
    {t : Triple U Z} {u : Dual ℝ U → G → Hilbert μ}
variable {f : Flag.Frame t κ} {w : ι → ℚ} {σ : DyadicLaw G} {a : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {θ : ℝ} (M : Measured S e (fun j => i (v j)) x t u)
    (letters : Letters σ e (fun j => i (v j)) (fun j => travel θ (w j)))
    (h : Marks f x w) (hθ : θ ∈ Ioc (0:ℝ) 1)

def RawRows (e : ExpChart G L) (X : ι → L) (u : Dual ℝ U → G → Hilbert μ) : Prop :=
  ∀ l j, RayPower e (fun g p => size p (u l g)) (X j) 1

def Effective (e : ExpChart G L) (X : ι → L) (u : Dual ℝ U → G → Hilbert μ)
    (f : Flag.Frame t κ) (w : ι → ℚ) (θ : ℝ) : Prop :=
  ∀ n j, RayPower e (fun g p => size p (u (reading f n) g)) (X j)
    (ray θ (w j) (f.w n))

variable (raw : RawRows e (fun j => i (v j)) u)

include h H letters raw hθ
omit [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L]
    [BorelSpace L] in
theorem System.initial_box (sys : System S e (fun j => i (v j)) x T u) (l : Dual ℝ U) :
    BoxCost (cap θ) (sample σ (sys.R.row l)) :=
  sys.row_box H v letters l fun j => ⟨1,by
    rw [mul_one]
    exact travel_le hθ.1.le (h.bounds j).2,raw l j⟩

variable [Fintype κ] [Finite τ] {b : Basis τ ℝ Z}
    (jnt : Joint b H v (ν.map e.exp.symm) θ (M.source ν σ) (M.centres ν σ b) t x w)

include hν jnt

theorem Measured.high_rows (l : Dual ℝ Z) (n : κ) :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e (cost θ (f.w n))
      ((M.sys l).R.first.map (reading f n))) := by
  let := hν
  rw [← M.observe_row]
  refine h.close hθ.1 jnt (M.halves H v hν letters f) ?_ n
  intro k
  let g := M.sys 0
  have E := g.initial_box H v letters h hθ raw (reading f k)
  exact ⟨cap θ + 1,((E.weak ν (e := e) (sample_cont σ (g.R.regular _).continuous)).strict
    (ν.map e.exp.symm) (by linarith : cap θ < cap θ + 1)).high⟩

theorem Measured.effective : Effective e (fun j => i (v j)) u f w θ := by
  intro n j
  have hs := cost_le hθ.1.le (f.bounds n).2
  have ha := one_le_travel hθ.1.le (h.bounds j).1
  rcases (hs.trans ha).eq_or_lt with he|hl
  · rw [ray,he,div_self (by linarith : travel θ (w j) ≠ 0)]
    exact raw _ _
  have hp := cost_lower (show θ ∈ Icc (0:ℝ) 1 from ⟨hθ.1.le,hθ.2⟩) (f.bounds n).1
  have o := (M.sys 0).initial_box H v letters h hθ raw (reading f n)
  have hr := M.high_rows H v hν letters h hθ raw jnt 0 n
  exact ((M.sys 0).power H v letters hν o (by linarith) (high_bounded hr) j hl).1

end QINilpotent.PaperI.Powers
