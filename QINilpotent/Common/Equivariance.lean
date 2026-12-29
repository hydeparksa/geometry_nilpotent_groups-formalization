module

public import QINilpotent.Common.Triple

@[expose] public section
namespace QINilpotent.Triple
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (t : Triple V Z)
    (g : V ≃ₗ[ℝ] V) (k : Z ≃ₗ[ℝ] Z)
    (h : ∀ x y z, t.T (g x) (g y) (g z) = k (t.T x y z))

include k h

theorem first_iff (x : V) : g x ∈ t.first ↔ x ∈ t.first := by
  rw [t.mem_first, t.mem_first]
  constructor
  · intro hx y z
    apply k.injective
    rw [← h, hx, map_zero]
  · intro hx y z
    obtain ⟨b, rfl⟩ := g.surjective y
    obtain ⟨c, rfl⟩ := g.surjective z
    rw [h, hx, map_zero]

theorem common_iff (z : V) : g z ∈ t.common ↔ z ∈ t.common := by
  rw [t.mem_common, t.mem_common]
  constructor
  · intro hz x y
    apply k.injective
    rw [← h, hz, map_zero]
  · intro hz x y
    obtain ⟨a, rfl⟩ := g.surjective x
    obtain ⟨b, rfl⟩ := g.surjective y
    rw [h, hz, map_zero]

theorem comparison_iff (E : Submodule ℝ V) (x : V) :
    g x ∈ t.comparison (E.map g.toLinearMap) ↔ x ∈ t.comparison E := by
  constructor
  · intro hx y z hz
    apply k.injective
    rw [← h, hx (g y) (g z) ⟨z, hz, rfl⟩, map_zero]
  · intro hx y z hz
    obtain ⟨b, rfl⟩ := g.surjective y
    obtain ⟨c, hc, rfl⟩ := hz
    change t.T (g x) (g b) (g c) = 0
    rw [h, hx b c hc, map_zero]

theorem restricted_iff (E : Submodule ℝ V) (x : V) :
    g x ∈ t.restricted (E.map g.toLinearMap) ↔ x ∈ t.restricted E := by
  constructor
  · rintro ⟨⟨a, ha, e⟩, hx⟩
    have eq : a = x := g.injective e
    refine ⟨eq ▸ ha, ?_⟩
    intro y hy z hz
    apply k.injective
    rw [← h, hx (g y) ⟨y, hy, rfl⟩ (g z) ⟨z, hz, rfl⟩, map_zero]
  · rintro ⟨ha, hx⟩
    refine ⟨⟨x, ha, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    change t.T (g x) (g b) (g c) = 0
    rw [h, hx b hb c hc, map_zero]

end QINilpotent.Triple
