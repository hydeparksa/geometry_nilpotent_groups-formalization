module

public import QINilpotent.PaperI.HullAction.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact spaces of probabilities fixed by a subgroup of the acting group. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]

namespace Motion
variable (T : Motion G Ω)

noncomputable def push (g : G) (ν : ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ν.map (T.act g)

theorem push_cont (g : G) : Continuous (T.push g) :=
  ProbabilityMeasure.continuous_map (T.shift g)

omit [BorelSpace Ω] in
theorem push_one (ν : ProbabilityMeasure Ω) : T.push 1 ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (T.act 1) ν = ν
  rw [show T.act 1 = id from funext T.one, Measure.map_id]

theorem push_mul (g k : G) (ν : ProbabilityMeasure Ω) :
    T.push (g*k) ν = T.push k (T.push g ν) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (T.act (g*k)) ν = Measure.map (T.act k) (Measure.map (T.act g) ν)
  rw [Measure.map_map (T.shift k).measurable (T.shift g).measurable, funext (T.mul g k)]
  rfl

def stabilizer (ν : ProbabilityMeasure Ω) : Subgroup G where
  carrier := {g | T.push g ν = ν}
  one_mem' := T.push_one ν
  mul_mem' {g k} hg hk := by
    change T.push (g*k) ν = ν
    rw [T.push_mul,show T.push g ν = ν from hg]
    exact hk
  inv_mem' {g} hg := by
    change T.push g⁻¹ ν = ν
    calc
      _ = T.push g⁻¹ (T.push g ν) := congrArg (T.push g⁻¹) (Eq.symm hg)
      _ = ν := by rw [← T.push_mul,mul_inv_cancel,T.push_one]

theorem mem_stabilizer (ν : ProbabilityMeasure Ω) (g : G) :
    g ∈ T.stabilizer ν ↔ MeasurePreserving (T.act g) ν ν :=
  ⟨fun h => ⟨(T.shift g).measurable,
    congrArg ProbabilityMeasure.toMeasure (show T.push g ν = ν from h)⟩,
    fun h => ProbabilityMeasure.toMeasure_injective h.map_eq⟩

def laws (D : Subgroup G) : Set (ProbabilityMeasure Ω) :=
  {ν | D ≤ T.stabilizer ν}

theorem mem_laws (ν : ProbabilityMeasure Ω) (D : Subgroup G) :
    ν ∈ T.laws D ↔ ∀ g ∈ D, T.push g ν = ν :=
  ⟨fun h _ hg => h hg,fun h _ hg => h _ hg⟩

theorem mem_top (ν : ProbabilityMeasure Ω) :
    ν ∈ T.laws ⊤ ↔ T.Invariant ν :=
  ⟨fun h g => (T.mem_stabilizer ν g).mp (h (Subgroup.mem_top g)),
    fun h g _ => (T.mem_stabilizer ν g).mpr (h g)⟩

theorem push_laws {D : Subgroup G} {ν : ProbabilityMeasure Ω} (h : ν ∈ T.laws D)
    {g : G} (hg : g ∈ Subgroup.normalizer (D : Set G)) : T.push g ν ∈ T.laws D := by
  rw [T.mem_laws] at h ⊢
  intro k hk
  rw [← T.push_mul,show g*k = (g*k*g⁻¹)*g by group, T.push_mul,
    h _ ((Subgroup.mem_normalizer_iff.mp hg k).mp hk)]

variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]

theorem laws_closed (D : Subgroup G) : IsClosed (T.laws D) := by
  rw [show T.laws D = ⋂ g ∈ D, {ν | T.push g ν = ν} by
    ext ν
    simp only [mem_iInter,mem_ofPred_eq,T.mem_laws]]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (T.push_cont g) continuous_id

theorem maximal_stabilizer [Nonempty Ω] :
    ∃ D : Subgroup G, (T.laws D).Nonempty ∧
      ∀ ν ∈ T.laws D, T.stabilizer ν ≤ D := by
  let S : Set (Subgroup G) := {D | (T.laws D).Nonempty}
  have start : ⊥ ∈ S := by
    let x := Classical.arbitrary Ω
    exact ⟨⟨Measure.dirac x, inferInstance⟩,fun _ hg => by rw [Subgroup.mem_bot.mp hg]; exact Subgroup.one_mem _⟩
  have chains : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c h hc y hy
    let : Nonempty c := ⟨⟨y,hy⟩⟩
    have dir : Directed (· ⊇ ·) (fun d : c => T.laws d) := by
      intro i j
      obtain ⟨k,hi,hj⟩ := hc.directedOn.directed_val i j
      exact ⟨k,fun _ h => le_trans hi h, fun _ h => le_trans hj h⟩
    obtain ⟨ν,hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun d : c => T.laws d) dir (fun d => h d.property)
      (fun _ => (T.laws_closed _).isCompact) (fun _ => T.laws_closed _)
    exact ⟨T.stabilizer ν, ⟨ν,fun _ h => h⟩, fun z hz => mem_iInter.mp hν ⟨z,hz⟩⟩
  obtain ⟨D, -, hD⟩ := zorn_le_nonempty₀ S chains ⊥ start
  exact ⟨D,hD.1,fun ν hν => hD.2 (show T.stabilizer ν ∈ S from ⟨ν,fun _ h => h⟩) hν⟩

end Motion

end QINilpotent.PaperI.Hull
