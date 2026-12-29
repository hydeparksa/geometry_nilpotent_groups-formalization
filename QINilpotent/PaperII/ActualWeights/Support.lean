module

public import QINilpotent.PaperII.ActualWeights.Mirror

/-! A calculus of forced occurrences using the actual operators and the real-root bound upstairs. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}

structure Support (A : Serre.Datum (Option ι)) (σ : (Option ι → ℤ) → Prop) : Prop where
  positive : ∀ ⦃a⦄, σ a → 0 < a none
  occurs : ∀ ⦃a⦄, σ a → Serre.slice ℝ A a ≠ ⊥
  turn : ∀ ⦃a⦄, σ a → ∀ o, σ (Serre.reflect A (some o) a)
  down : ∀ ⦃a o⦄, σ a → Serre.mark A (some o) a < 0 → σ (a + Serre.unit (some o))
  up : ∀ ⦃a o⦄, σ a → 0 < Serre.mark A (some o) a → σ (a - Serre.unit (some o))
  lift : ∀ ⦃a b o⦄, σ a → Serre.RealDegree A a → a = b + Serre.unit (some o) →
    Serre.mark A (some o) b < 0 → Serre.RealDegree A b → 0 ≤ b → σ b

namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

def present (a : Option ι → ℤ) := 0 < a none ∧ s₀.fibre a ≠ ⊥

theorem support : Support d.matrix s₀.present where
  positive _ h := h.1
  occurs _ h := s₀.occurs (s₀.active_iff.mp h.2)
  turn a h o := by
    refine ⟨by simpa [Serre.reflect,Serre.unit] using h.1,(Submodule.ne_bot_iff _).mpr ?_⟩
    obtain ⟨z,k,n⟩ := (Submodule.ne_bot_iff _).mp h.2
    exact ⟨_,s₀.turn h.1 k o,m.ρ.nonzero
      (mem_K.mp (principal_sub _ ((d.lowering o).weyl_mem d.toChamber))).1 n⟩
  down a o h v := by
    refine ⟨by simpa [Serre.unit] using h.1,(Submodule.ne_bot_iff _).mpr ?_⟩
    obtain ⟨z,k,n⟩ := (Submodule.ne_bot_iff _).mp h.2
    exact ⟨_,s₀.shift_down h.1 k o,s₀.descend h.1 k n v⟩
  up a o h v := by
    refine ⟨by simpa [Serre.unit] using h.1,(Submodule.ne_bot_iff _).mpr ?_⟩
    obtain ⟨z,k,n⟩ := (Submodule.ne_bot_iff _).mp h.2
    exact ⟨_,s₀.shift_up h.1 k o,s₀.ascend h.1 k n v⟩
  lift a b o h r u t v p := by
    have j : 0 < b none := by simpa [u,Serre.unit] using h.1
    obtain ⟨l,w⟩ := d.symmetriser.lengths r
    have q : 0 < d.symmetriser.sq a := w.symm ▸ mul_pos two_pos (d.scale_pos l)
    exact ⟨j,s₀.active_iff.mpr (s₀.backward (s₀.active_iff.mp h.2) q u j t (v.occurs ℝ p))⟩

end Spectrum

end QINilpotent.PaperII.Higher
