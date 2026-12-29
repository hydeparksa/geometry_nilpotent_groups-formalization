module

public import QINilpotent.PaperII.ImageSource.Data

/-! Tests on the selected lowerings suffice, including for a multiple simple root space. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {ι : Type*} {R : Rules ι}

namespace Source
variable (s : Source M Y μ x R)

theorem peak_spans : s.peak.Spans := by
  intro P h b
  have t : hSpace T μ ≤ P := by
    intro v m
    obtain ⟨t,rfl⟩ := s.scalar m
    exact P.smul_mem t h
  have u : Submodule.span ℝ (Set.range s.F) ≤ preserving P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩ v a
    exact b j v a
  have a := simple_suffices s.toChamber s.highest t (fun _ m => (s.cover _ m).trans u)
  rw [s.spans] at a
  exact fun v => a trivial

theorem generate {P : Submodule ℝ (V →L[ℝ] V)} (c : BracketClosed P)
    (test : ∀ i, s.F i ∈ P ∧ (s.F i)† ∈ P) : derived (alg M) ≤ P := by
  have h (α) (a : α ∈ nodes M Y) (X) (b : X ∈ rootSpace M T (-α)) :
      X ∈ P ∧ X† ∈ P := by
    have q := s.cover α a b
    clear b
    induction q using Submodule.span_induction with
    | mem _ m => obtain ⟨i,rfl⟩ := m; exact test i
    | zero => exact ⟨P.zero_mem,by rw [map_zero]; exact P.zero_mem⟩
    | add _ _ _ _ h g => exact ⟨P.add_mem h.1 g.1,by rw [map_add]; exact P.add_mem h.2 g.2⟩
    | smul t _ _ h => exact ⟨P.smul_mem t h.1,by rw [adj_smul]; exact P.smul_mem t h.2⟩
  exact derived_generated s.toSummit c (fun _ a _ b => (h _ a _ b).1)
    (fun _ a _ b => (h _ a _ b).2)

theorem action {W : Type*} [LieRing W] [LieAlgebra ℝ W] {f : V →ₗ[ℝ] W}
    (b : ∀ i, s.F i ∈ acting f ∧ (s.F i)† ∈ acting f) :
    ∀ X ∈ derived (alg M), ∃ A, Acts f X A :=
  fun _ m => s.generate (acting_closed f) b m

end Source

end QINilpotent.PaperII.Images
