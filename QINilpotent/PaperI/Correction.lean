module

public import QINilpotent.Common.Triple
public import Mathlib.Order.Filter.Tendsto

/-! Paper I §17, central correction after Lemma 17.1.
C is the space of two-chains, d the bracket and Z the central target.
The projection onto cycles must be fixed before taking any limits. -/
@[expose] public section
namespace QINilpotent.PaperI
open Filter
variable {C G Z : Type*} [AddCommGroup C] [Module ℝ C]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup Z] [Module ℝ Z]

theorem split_boundary (d : C →ₗ[ℝ] G) :
    ∃ s : G →ₗ[ℝ] C, ∀ c, d (s (d c)) = d c := by
  obtain ⟨r, hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨s, hs⟩ := r.exists_extend
  refine ⟨s, fun c => ?_⟩
  have eq : s (d c) = r (d.rangeRestrict c) :=
    LinearMap.congr_fun hs (d.rangeRestrict c)
  rw [eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (d.rangeRestrict c))

/-- The residual Ω + L∂ is exactly Ω evaluated on a fixed cycle.
This works for all indices at once, with no bound on Ω outside the kernel. -/
theorem central_correction (d : C →ₗ[ℝ] G) (ω : ℕ → C →ₗ[ℝ] Z) :
    ∃ (L : ℕ → G →ₗ[ℝ] Z) (p : C →ₗ[ℝ] C),
      (∀ c, d (p c) = 0) ∧ (∀ c, d c = 0 → p c = c) ∧
      ∀ j c, ω j c + L j (d c) = ω j (p c) := by
  obtain ⟨s, hs⟩ := split_boundary d
  refine ⟨fun j => -(ω j).comp s, LinearMap.id - s.comp d, ?_, ?_, ?_⟩
  · intro c
    change d (c - s (d c)) = 0
    rw [map_sub, hs, sub_self]
  · intro c hc
    change c - s (d c) = c
    rw [hc, map_zero, sub_zero]
  · intro j c
    change ω j c + -ω j (s (d c)) = ω j (c - s (d c))
    rw [map_sub, sub_eq_add_neg]

theorem residual_limit (d : C →ₗ[ℝ] G) (ω : ℕ → C →ₗ[ℝ] Z) (target : Filter Z)
    (cycles : ∀ c, d c = 0 → Tendsto (fun j => ω j c) atTop target) :
    ∃ L : ℕ → G →ₗ[ℝ] Z, ∀ c, Tendsto (fun j => ω j c + L j (d c)) atTop target := by
  obtain ⟨L, p, hp, _, h⟩ := central_correction d ω
  refine ⟨L, fun c => ?_⟩
  simp only [h]
  exact cycles (p c) (hp c)

end QINilpotent.PaperI
