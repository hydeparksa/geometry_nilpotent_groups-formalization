module

public import QINilpotent.PaperI.OrderedTorsion.Commute

/-! The subspace killed by some power of a fixed derivative modulo
high estimates is a submodule for all invariant operators. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {P : (ℕ → Ω → ℝ) → Prop} (C : Costs P) (H : Stratified e δ i c)
    {X Y : L} {u : Family e μ}

def torsion (ν : Measure L) [IsAddHaarMeasure ν] (X : L) : Submodule ℝ (Family e μ) where
  carrier := {u | ∃ k : ℕ, High P ν ((D (stratifiedLaw H) X ^ k) u)}
  zero_mem' := ⟨0, by rw [map_zero]; exact .zero C _⟩
  add_mem' := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rw [map_add]
    exact (ha.extend_D C H (le_max_left _ _)).add C (hb.extend_D C H (le_max_right _ _))
  smul_mem' := by
    rintro r u ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [map_smul]
    exact hk.smul C _

theorem mem_torsion : u ∈ torsion C H ν X ↔
    ∃ k : ℕ, High P ν ((D (stratifiedLaw H) X ^ k) u) := Iff.rfl

theorem torsion_of_high (h : High P ν u) (X : L) : u ∈ torsion C H ν X :=
  ⟨0,by rwa [pow_zero,one_apply_eq_self]⟩

theorem torsion_of_derivative (h : High P ν (D (stratifiedLaw H) X u)) :
    u ∈ torsion C H ν X := ⟨1,by rwa [pow_one]⟩

theorem torsion_derivative (h : u ∈ torsion C H ν X) (Y : L) :
    D (stratifiedLaw H) Y u ∈ torsion C H ν X :=
  High.nilpotent_derivative C H h Y

theorem torsion_power (h : u ∈ torsion C H ν X) (Y : L) (n : ℕ) :
    (D (stratifiedLaw H) Y ^ n) u ∈ torsion C H ν X := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact torsion_derivative ν C H ih Y

theorem torsion_congr {v : Family e μ} (h : High P ν (u-v)) :
    u ∈ torsion C H ν X ↔ v ∈ torsion C H ν X := by
  have t := torsion_of_high ν C H h X
  constructor
  · intro hu
    simpa only [sub_sub_cancel] using (torsion C H ν X).sub_mem hu t
  · intro hv
    simpa only [sub_add_cancel] using (torsion C H ν X).add_mem t hv

end Ordered

end QINilpotent.PaperI
