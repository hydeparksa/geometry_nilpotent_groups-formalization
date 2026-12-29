module

public import QINilpotent.PaperI.PowerAdapted.Directions

/-! On the full subgroup the cost is the weight. On the subgroup over the first kernel it is two thirds of the weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe v
variable {G L U Z : Type*} {κ : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {N : Submodule ℝ L}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {P : L →ₗ[ℝ] U} {f : Flag.Frame t κ}
    {d : Dual ℝ U → G → ℝ≥0∞ → ℝ}
variable {D J : Subgroup G} [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ}
    (C : CentralFiltration e c) (onD : e.matches D N)
    (onJ : e.matches J (N ⊓ t.first.comap P)) (sub : J ≤ D)
    (len : ∀ l, Length D (d l))

structure GroupPowers (e : ExpChart G L) (N : Submodule ℝ L) (P : L →ₗ[ℝ] U)
    (f : Flag.Frame t κ) (d : Dual ℝ U → G → ℝ≥0∞ → ℝ) (D J : Subgroup G) : Prop where
  flows : FlowPowers e N P f d
  ordinary : ∀ k, PowerOn D (d (reading f k)) (f.w k:ℝ)
  restricted : ∀ k, PowerOn J (d (reading f k)) (2 * (f.w k:ℝ) / 3)

include len C

include onJ sub in
theorem FlowPowers.restricted (p : FlowPowers e N P f d) (k : κ) :
    PowerOn J (d (reading f k)) (2 * (f.w k:ℝ) / 3) := by
  have hp : 0 < (f.w k:ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (f.bounds k).1)
  apply (sub_length (len _) sub).intrinsic (C := C) onJ (by positivity)
  intro Y hY
  have r := p k Y hY.1 1 ⟨by norm_num,le_rfl⟩ (f.first_le hY.2)
  rwa [Rat.cast_one,show (f.w k:ℝ) / (1 + 1/2) = 2 * (f.w k:ℝ) / 3 by ring] at r

variable [Fintype κ] (onto : Function.Surjective (P.comp N.subtype))
include onto onD

theorem ListPowers.ordinary (p : ListPowers e N P f d) (k : κ) :
    PowerOn D (d (reading f k)) (f.w k:ℝ) := by
  obtain ⟨_,X,w,hx,span,m,_,_⟩ := adapted_list P f onto N.zero_mem
    (show (1:ℚ) ∈ Icc (1/2:ℚ) 1 from ⟨by norm_num,le_rfl⟩) (by rw [map_zero]; exact Submodule.zero_mem _)
  have hp : 0 < (f.w k:ℝ) := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (f.bounds k).1)
  refine intrinsic_span (len _) onD C hp.le hx span fun j => (p X w hx span m k j).raise ?_
  have h : ((1/2:ℚ):ℝ) ≤ (w j:ℝ) := Rat.cast_le.mpr (m.bounds j).1
  norm_num at h
  exact div_le_self hp.le (by linarith)

include onJ sub in
theorem ListPowers.groups (p : ListPowers e N P f d) : GroupPowers e N P f d D J :=
  ⟨p.flows onto,p.ordinary C onD len onto,(p.flows onto).restricted C onJ sub len⟩

end QINilpotent.PaperI.Powers
