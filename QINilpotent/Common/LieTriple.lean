module

public import QINilpotent.Common.Triple

@[expose] public section
namespace QINilpotent
variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup V] [Module ℝ V]

/-- Pull the triple bracket back along the inclusion of the horizontal space. -/
def lieTriple (i : V →ₗ[ℝ] L) : Triple V L where
  T := {
    toFun := fun x => LinearMap.mk₂ ℝ (fun y z => ⁅i x, ⁅i y, i z⁆⁆)
      (by intros; rw [map_add, add_lie, lie_add])
      (by intros; rw [map_smul, smul_lie, lie_smul])
      (by intros; rw [map_add, lie_add, lie_add])
      (by intros; rw [map_smul, lie_smul, lie_smul])
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      simp only [map_add, LinearMap.mk₂_apply, add_lie, LinearMap.add_apply]
    map_smul' := by
      intro r x
      apply LinearMap.ext
      intro z
      apply LinearMap.ext
      intro w
      simp only [map_smul, LinearMap.mk₂_apply, smul_lie, LinearMap.smul_apply,
        RingHom.id_apply] }
  skew := by
    intro x y z
    change ⁅i x, ⁅i y, i z⁆⁆ = -⁅i x, ⁅i z, i y⁆⁆
    rw [← lie_neg, lie_skew]
  cyclic := fun x y z => lie_jacobi (i x) (i y) (i z)

/-- For a horizontal inclusion i this is the second layer. -/
def secondLayer (i : V →ₗ[ℝ] L) : Submodule ℝ L :=
  Submodule.span ℝ {b | ∃ y z, ⁅i y, i z⁆ = b}

theorem first_iff_centralises (i : V →ₗ[ℝ] L) (x : V) :
    x ∈ (lieTriple i).first ↔ ∀ b ∈ secondLayer i, ⁅i x, b⁆ = 0 := by
  rw [Triple.mem_first]
  constructor
  · intro h
    let central : L →ₗ[ℝ] L := {
      toFun := fun b => ⁅i x, b⁆
      map_add' := fun _ _ => lie_add _ _ _
      map_smul' := fun _ _ => lie_smul _ _ _ }
    have sub : secondLayer i ≤ central.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,z,rfl⟩
      exact h y z
    exact fun _ hb => sub hb
  · intro h y z
    exact h _ (Submodule.subset_span ⟨y,z,rfl⟩)

theorem two_nonzero_brackets (i : V →ₗ[ℝ] L) (h : (lieTriple i).first = ⊥)
    (x : V) (hx : x ≠ 0) :
    (∃ y, ⁅i x, i y⁆ ≠ 0) ∧ (∃ b ∈ secondLayer i, ⁅i x, b⁆ ≠ 0) := by
  have hn : x ∉ (lieTriple i).first := by rw [h]; exact hx
  constructor
  · by_contra! hz
    apply hn
    rw [Triple.mem_first]
    intro y z
    change ⁅i x, ⁅i y, i z⁆⁆ = 0
    rw [leibniz_lie, hz, hz, zero_lie, lie_zero, add_zero]
  · rw [first_iff_centralises] at hn
    push Not at hn
    exact hn

end QINilpotent
