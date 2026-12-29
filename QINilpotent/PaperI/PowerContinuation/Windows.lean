module

public import QINilpotent.PaperI.PowerContinuation.Endpoint

/-! High squares and joint windows for any endpoint dilation of the full list. -/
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

    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] [Fintype κ] [FiniteDimensional ℝ Z]
    (M : Measured S e (fun j => i (v j)) x t u) (J : Substitution H)
    (h : Marks f x w) (raw : RawRows e (fun j => i (v j)) u)
    {B : Submodule ℝ U} (off : TwoSlow t B) {γ : ℝ} (hg : γ ∈ Ico (0:ℝ) 1)
    (imp : Improved e (fun j => i (v j)) u B γ)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) (fun j => (w j:ℝ) + 1/2))
include h J raw off hg imp hν list

theorem Measured.endpoint_high (l : Dual ℝ Z) (n : κ) :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e (f.w n:ℝ)
      ((M.sys l).R.first.map (reading f n))) := by
  have E := M.endpoint H v J h raw off hg imp
  have h₁ : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos,le_rfl⟩
  have fit := later_fit h h₁ h₁ (show (0:ℝ) < 1/8 by norm_num) (by norm_num)
    le_rfl (by norm_num) E
  have d : Letters σ e (fun j => i (v j)) (fun j => travel 1 (w j)) := by
    simpa only [travel_one] using list
  have eq := M.joint H v hν raw f.e (Module.finBasis ℝ Z) d fit
    (fun j => travel_three h₁ (h.bounds j).2)
  simpa only [cost_one] using M.high_rows H v hν d h h₁ raw eq l n

theorem Measured.endpoint_windows (l : Dual ℝ Z) (n : κ) :
    ∃ p : ℕ → Hilbert μ, ∀ j, (f.w n:ℝ) < (w j:ℝ) + 1/2 →
      ∃ q : ℕ → Hilbert μ, ReturnWindow e S (i (v j)) ((w j:ℝ)+1/2) (f.w n:ℝ)
        (((M.sys l).equations j).speed (reading f n)) p q := by
  have h₁ : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos,le_rfl⟩
  have d : Letters σ e (fun j => i (v j)) (fun j => travel 1 (w j)) := by
    simpa only [travel_one] using list
  have old := (M.sys l).initial_box H v d h h₁ raw (reading f n)
  have ht := M.endpoint_high H v J h raw off hg imp hν list l n
  have hs : 0 < (f.w n:ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (f.bounds n).1)
  exact (M.sys l).windows H v list hν old hs ht

end QINilpotent.PaperI.Powers
