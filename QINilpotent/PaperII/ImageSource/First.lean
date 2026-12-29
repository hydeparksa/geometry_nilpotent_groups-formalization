module

public import QINilpotent.PaperII.ImageSource.Generate

/-! A word at height one has just one letter. Checking a linear identity on the first descendants therefore suffices. -/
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

theorem first (a : α ∈ nodes M Y) {P : Submodule ℝ V} (b : ∀ i, s.F i x ∈ P) :
    hSpace T (μ - α) ≤ P := by
  obtain ⟨H,d⟩ := outside s.toChamber (Set.empty_subset _)
  have one (γ) (g : γ ∈ nodes M Y) : γ H = 1 := d.unit γ g (by simp)
  have t {ν : T →ₗ[ℝ] ℝ} {y : V} (h : Word M μ (nodes M Y) ν y) (l : ν H = μ H - 1) :
      y ∈ P := by
    cases h with
    | start => linarith
    | @lower ν v γ X w g m =>
      rw [LinearMap.sub_apply,one γ g] at l
      have u := w.restrict d (sub_left_inj.mp l)
      have r : v ∈ hSpace T μ := by
        cases u with
        | start p => exact p
        | lower _ f => exact False.elim f
      obtain ⟨t,rfl⟩ := s.scalar r
      rw [map_smul]
      apply P.smul_mem
      have h := s.cover γ g m
      clear m
      induction h using Submodule.span_induction with
      | mem _ z => obtain ⟨j,rfl⟩ := z; exact b j
      | zero => exact P.zero_mem
      | add _ _ _ _ u v => exact P.add_mem u v
      | smul k _ _ u => exact P.smul_mem k u
  exact (s.at_weight _).trans (Submodule.span_le.mpr
    (fun _ m => t m (by rw [LinearMap.sub_apply,one α a])))

theorem test {W : Type*} [LieRing W] [LieAlgebra ℝ W] {f : V →ₗ[ℝ] W}
    (b : ∀ i, ⁅f x,f (s.F i x)⁆ = 0) :
    ∀ α ∈ nodes M Y, ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ - α), ⁅f v,f w⁆ = 0 := by
  intro α a v m w n
  obtain ⟨t,rfl⟩ := s.scalar m
  have k := s.first a (P := LinearMap.ker ((LieModule.toEnd ℝ W W (f x)).comp f))
    (fun j => b j) n
  change ⁅f x,f w⁆ = 0 at k
  rw [map_smul,smul_lie,k,smul_zero]

end Source

end QINilpotent.PaperII.Images
