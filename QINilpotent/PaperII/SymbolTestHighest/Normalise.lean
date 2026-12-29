module

public import QINilpotent.PaperII.SymbolTestHighest.Projection

/-! Normalise a complex character to take the value one on the top line, preserving a nonzero coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open NormedSpace
variable {X : V →L[ℝ] V}
variable {f : Frame H Y μ} {w : Chain L n →ₗ[ℝ] ℂ}
    {ξ : V →ₗ[ℝ] ℂ} {U : Chain L n →ₗ[ℝ] Bundle H} {m : ℝ}

variable (g : Generated (fullGroup H.horizontal) Y μ) (d : Line Y μ)

include g in
theorem Line.seen (z : ξ ≠ 0) : ∃ A ∈ operators (fullGroup H.horizontal), ξ (A d.x) ≠ 0 := by
  by_contra! h
  have t : Orbit.cyclic (fullGroup H.horizontal) (hSpace T μ) ≤ LinearMap.ker ξ := by
    refine cyclic_le ?_
    intro A m v b
    change ξ (A v) = 0
    rw [← d.scalar b,map_smul,map_smul,h A (principal_sub _ m),smul_zero]
  rw [g.spans] at t
  exact z (LinearMap.ext fun v => t (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V)))

include g in
theorem normalise (cov : Covariant H U) (s : Character ((act H).comp i) U ξ w)
    (z : ξ ≠ 0) (v : w ≠ 0) :
    ∃ ξ' w', Character ((act H).comp i) U ξ' w' ∧ ξ' d.x = 1 ∧ w' ≠ 0 := by
  obtain ⟨_,⟨a,m,rfl⟩,t⟩ := d.seen g z
  have c := (cov.character s ⟨a,m,rfl⟩).scale (ξ (operator a d.x))⁻¹ 1
  rw [one_smul] at c
  refine ⟨_,_,c,inv_mul_cancel₀ t,?_⟩
  let σ : fullGroup H.horizontal := ⟨a,m⟩
  intro u
  apply v
  ext B
  have p := LinearMap.congr_fun u (pushChain (lift σ⁻¹) _ B)
  have e : pushChain (lift σ) _ (pushChain (lift σ⁻¹) _ B) = B := by
    simpa only [inv_inv] using inv_push σ⁻¹ B
  change w (pushChain (lift σ) _ (pushChain (lift σ⁻¹) _ B)) = 0 at p
  rwa [e] at p

def supported (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (w : Chain L n →ₗ[ℝ] ℂ) :=
  {δ | ∃ j C, Pure H μ j δ C ∧ w C ≠ 0}

theorem supported_le : supported H μ w ⊆ spectrum H μ n := by
  rintro δ ⟨j,C,h,t⟩
  exact ⟨j,C,h,fun p => t (p ▸ map_zero w)⟩

theorem supported_nonempty (f : Frame H Y μ) (v : w ≠ 0) :
    (supported H μ w).Nonempty := by
  by_contra t
  apply v
  apply LinearMap.ext
  intro C
  change w C = 0
  induction C using pure_induction f with
  | base j δ B h => exact of_not_not fun z => t ⟨δ,j,B,h,z⟩
  | zero => rw [map_zero]
  | add A B h k => rw [map_add,h,k,add_zero]
  | mul r B h => rw [map_smul,h,smul_zero]

def Candidates (H : Stratified e D i c) (d : Line Y μ)
    (U : Chain L n →ₗ[ℝ] Bundle H) :=
  {δ | ∃ ξ w, Character ((act H).comp i) U ξ w ∧ ξ d.x = 1 ∧ δ ∈ supported H μ w}

theorem finite_candidates : (Candidates H d U).Finite :=
  (finite_spectrum H μ n).subset fun _ ⟨_,_,_,_,p⟩ => supported_le p

end SymbolTest

end QINilpotent.PaperII
