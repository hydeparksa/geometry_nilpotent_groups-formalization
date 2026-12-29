module

public import QINilpotent.PaperI.ScaleSmall.Spatial

/-! The additive error is uniformly sublinear in every finite moment on compact word balls. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] {B : Set G} {f : G → Hilbert μ}
    (T : Spatial S) (h : Additive S f) (hf : ∀ g, All (f g))

namespace Additive
variable (bound : ∀ p : ENNReal, 2 ≤ p → p ≠ ⊤ → ∃ M : ℝ, ∀ g ∈ B, size p (f g) ≤ M)
include T h hf bound

omit [IsProbabilityMeasure μ] in
theorem raw (p : ENNReal) (hp : 2 ≤ p) (ht : p ≠ ⊤) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∀ g ∈ B^n, size p (f g) ≤ M*n := by
  obtain ⟨M,hm⟩ := bound p hp ht
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),ball_bound ?_ ?_ ?_⟩
  · rw [h.one,zero]
  · intro g k
    rw [h]
    exact (size_add (hf g) (le_trans (by norm_num) hp) ht _).trans
      (by rw [T.size_eq])
  · exact fun g hg => (hm _ hg).trans (le_max_left _ _)

variable [TopologicalSpace G] [SecondCountableTopology G] [Group.IsNilpotent G]
    (strong : S.Strong) (cont : Continuous f) (red : ∀ g, f g ∈ (Space.fixed S ⊤).Wᗮ)
include strong cont red

theorem moments (hb : IsCompact B) (p : ENNReal) (ht : p ≠ ⊤) :
    Small B (fun g => size p (f g)) := by
  have sm : Small B (fun g => lpNorm (f g) 2 μ) := h.little strong cont red hb
  apply sm.all hf _ _ ht
  intro k hk
  apply h.raw T hf bound _ _ (by finiteness)
  exact le_mul_of_one_le_right' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)

end Additive

end QINilpotent.PaperI.Scaling
