module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Basic.Real.Basic

/-! Paper I §6 and Paper II §1.2. The abstract tensor also applies to the
leading tensor in the flag construction, before any Lie realisation. -/
@[expose] public section
namespace QINilpotent

structure Triple (V Z : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] where
  T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] Z
  skew : ∀ x y z, T x y z = - T x z y
  cyclic : ∀ x y z, T x y z + T y z x + T z x y = 0

namespace Triple
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (t : Triple V Z)

def first : Submodule ℝ V := t.T.ker

def common : Submodule ℝ V where
  carrier := {z | ∀ x y, t.T x y z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x y
    simp [ha x y, hb x y]
  smul_mem' := by
    intro r a ha x y
    simp [ha x y]

theorem mem_first {x : V} : x ∈ t.first ↔ ∀ y z, t.T x y z = 0 := by
  change t.T x = 0 ↔ _
  constructor
  · intro h y z
    rw [h]
    rfl
  · intro h
    exact LinearMap.ext fun y => LinearMap.ext fun z => h y z

theorem mem_common {z : V} : z ∈ t.common ↔ ∀ x y, t.T x y z = 0 := Iff.rfl

theorem middle_zero {v : V} (hv : v ∈ t.common) (x y : V) : t.T x v y = 0 := by
  rw [t.skew, (t.mem_common.mp hv) x y, neg_zero]

theorem common_le_first : t.common ≤ t.first := by
  intro v hv
  apply t.mem_first.mpr
  intro x y
  have h := t.cyclic v x y
  rw [t.mem_common.mp hv x y, t.middle_zero hv y x, add_zero, add_zero] at h
  exact h

/-- K(E) from the translation comparison. -/
def comparison (E : Submodule ℝ V) : Submodule ℝ V where
  carrier := {x | ∀ y z, z ∈ E → t.T x y z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb y z hz
    simp [ha y z hz, hb y z hz]
  smul_mem' := by
    intro r a ha y z hz
    simp [ha y z hz]

/-- D_E, regarded as a subspace of the ambient horizontal layer. -/
def restricted (E : Submodule ℝ V) : Submodule ℝ V where
  carrier := {x | x ∈ E ∧ ∀ y ∈ E, ∀ z ∈ E, t.T x y z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨E.add_mem ha.1 hb.1, fun y hy z hz => by simp [ha.2 y hy z hz, hb.2 y hy z hz]⟩
  smul_mem' := by
    intro r a ha
    exact ⟨E.smul_mem r ha.1, fun y hy z hz => by simp [ha.2 y hy z hz]⟩

theorem comparison_antitone : Antitone t.comparison := by
  intro E F h x hx y z hz
  exact hx y z (h hz)

theorem comparison_top : t.comparison ⊤ = t.first := by
  ext x
  rw [t.mem_first]
  change (∀ y z, z ∈ (⊤ : Submodule ℝ V) → t.T x y z = 0) ↔ _
  simp

theorem comparison_common : t.comparison t.common = ⊤ := by
  apply top_unique
  intro x _ y z hz
  exact t.mem_common.mp hz x y

end Triple
end QINilpotent
