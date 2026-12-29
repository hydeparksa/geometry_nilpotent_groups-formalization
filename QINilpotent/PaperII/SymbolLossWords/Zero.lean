module

public import QINilpotent.PaperII.SymbolLossWords.Span

/-! A word without loss lies on the top line, and is zero if its degree exceeds one. A bivector cannot have zero loss. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable (g : Generated (fullGroup H.horizontal) Y μ)

include g

theorem Atom.zero (d : Line Y μ) (b : Atom H Y μ j δ x) (h : δ = 0) :
    x = 0 ∨ j = 0 ∧ ∃ s : ℝ, x = s • i d.x := by
  induction b with
  | @start ν v t =>
    have m : v ∈ hSpace T μ := (sub_eq_zero.mp h).symm ▸ t.weight
    exact Or.inr ⟨rfl,d.α v,by rw [← map_smul,d.scalar m]⟩
  | @next ν v j κ y t b ih =>
    have p : μ-ν = 0 ∧ κ = 0 := by
      rcases split_loss g (Word.loss t) b.loss (Or.inl h) with l|l
      · rw [l,zero_add] at h
        exact ⟨l,h⟩
      rw [l,add_zero] at h
      exact ⟨h,l⟩
    have m : v ∈ hSpace T μ := (sub_eq_zero.mp p.1).symm ▸ t.weight
    left
    rcases ih p.2 with rfl|⟨_,u,rfl⟩
    · exact map_zero _
    rw [← d.scalar m,map_smul i,map_smul,map_smul,smul_apply,ExpChart.ad_self H.smooth,
      smul_zero,smul_zero]

theorem Atom.axis_zero (d : Line Y μ) (b : Atom H Y μ j δ x) (h : δ ≠ 0) :
    axis H d.α x = 0 := by
  cases b with
  | start t => rw [axis_first,axis_off g d t.weight (sub_ne_zero.mp h)]
  | next _ _ => exact axis_ad H d _ _

theorem two_minimum (b : Pure H μ q δ B₂) (h : B₂ ≠ 0) : 2 ≤ q := by
  by_contra v
  apply h
  change B₂ ∈ (⊥ : Submodule ℝ _)
  refine atom_two g b _ ?_
  intro j κ x k ν y _ _ u _
  omega

theorem loss_nonzero (d : Line Y μ) (b : Pure H μ q δ B₂) (h : B₂ ≠ 0) : δ ≠ 0 := by
  intro l
  apply h
  change B₂ ∈ (⊥ : Submodule ℝ _)
  refine atom_two g b _ ?_
  intro j κ x k ν y a c _ e
  have t := e.symm.trans l
  have p : κ = 0 ∧ ν = 0 := by
    rcases split_loss g a.loss c.loss (Or.inl t) with u|u
    · rw [u,zero_add] at t
      exact ⟨u,t⟩
    rw [u,add_zero] at t
    exact ⟨t,u⟩
  rw [Submodule.mem_bot]
  rcases a.zero g d p.1 with rfl|⟨_,r,rfl⟩
  · rw [map_zero,LinearMap.zero_apply]
  rcases c.zero g d p.2 with rfl|⟨_,s,rfl⟩
  · rw [map_zero]
  rw [map_smul,map_smul,LinearMap.smul_apply,pair_zero,smul_zero,smul_zero]

end SymbolLoss

end QINilpotent.PaperII
