module

public import QINilpotent.PaperI.CostQuotient.Difference

/-! Families at a prescribed power, modulo all strictly smaller powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}

noncomputable def budget (μ : Measure Ω) (h : ℝ) : Submodule ℝ (ℝ → Hilbert μ) where
  carrier := {x | (∀ r, All (x r)) ∧ Cost h (moments x)}
  zero_mem' := ⟨fun _ => All.zero,(Cost.zero h).mono fun _ _ p _ _ => (zero p).le⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun r => (a r).add (c r),(b.add d).mono fun r _ _ hp ht =>
      size_add (a r) (le_trans (by norm_num) hp) ht _⟩
  smul_mem' := by
    rintro t x ⟨a,b⟩
    exact ⟨fun r => (a r).smul t,(b.scale (abs_nonneg t)).mono
      fun _ _ p _ _ => (size_smul p t _).le⟩

noncomputable def negligible (μ : Measure Ω) (h : ℝ) : Submodule ℝ (budget μ h) where
  carrier := {x | Below h (moments x.val)}
  zero_mem' := (Below.zero h).mono fun _ _ p _ _ => (zero p).le
  add_mem' := fun {x _} a b => (Below.add a b).mono fun r _ _ hp ht =>
    size_add (x.property.1 r) (le_trans (by norm_num) hp) ht _
  smul_mem' := fun t _ a => (Below.scale a (abs_nonneg t)).mono
    fun _ _ p _ _ => (size_smul p t _).le

abbrev AtPower (μ : Measure Ω) (h : ℝ) := (budget μ h) ⧸ (negligible μ h)

noncomputable def atPower (h : ℝ) (x : ℝ → Hilbert μ) (b : x ∈ budget μ h) : AtPower μ h :=
  (negligible μ h).mkQ ⟨x,b⟩

theorem atPower_eq {b : x ∈ budget μ h} {c : y ∈ budget μ h} :
    atPower h x b = atPower h y c ↔ Below h (moments (x-y)) := Submodule.Quotient.eq _

theorem atPower_zero {b : x ∈ budget μ h} :
    atPower h x b = 0 ↔ Below h (moments x) := Submodule.Quotient.mk_eq_zero _

end QINilpotent.PaperI.Scaling
