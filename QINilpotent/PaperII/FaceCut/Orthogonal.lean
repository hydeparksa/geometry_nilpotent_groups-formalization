module

public import QINilpotent.PaperII.FaceCut.Selected

/-! Distinct selected multidegrees are orthogonal in the ambient model, even across different strata. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut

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
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem scale (k : 0 < a none) (h : z ∈ s₀.fibre a) :
    m.ρ.act ((2:ℝ) • 1) z = (2:ℝ)^(a none).toNat • z := by
  apply m.map.injective
  rw [← m.intertwine (scalar_blocks H _ two_pos),extend_dilation H two_pos,map_smul]
  exact s₀.graded_scalar k (s₀.mem_fibre.mp h) two_pos

theorem orthogonal (k : 0 < a none) (l : 0 < b none) (n : a ≠ b)
    (u : z ∈ s₀.fibre a) (v : w ∈ s₀.fibre b) : ⟪z,w⟫ = 0 := by
  by_cases t : a none = b none
  · exact s₀.perpendicular k t n u v
  have g : (2:ℝ)^(a none).toNat ≠ (2:ℝ)^(b none).toNat :=
    (pow_right_strictMono₀ (one_lt_two : (1:ℝ)<2)).injective.ne (by omega)
  have f := ContinuousLinearMap.adjoint_inner_right (m.ρ.act ((2:ℝ) • 1)) z w
  rw [← m.ρ.adj,show (((2:ℝ) • (1 : V →L[ℝ] V))†) = (2:ℝ) • 1 by simp,
    s₀.scale k u,s₀.scale l v,real_inner_smul_left,real_inner_smul_right] at f
  exact (mul_eq_mul_right_iff.mp f.symm).resolve_left g

end Spectrum

structure Selection (s₀ : Spectrum d m) (p : Ramp ι) (F₀ : Finset (Option ι → ℤ)) : Prop where
  mem : ∀ a, a ∈ F₀ ↔ s₀.present a ∧ 0 < p.score a
  real : ∀ a ∈ F₀, Serre.RealDegree d.matrix a

end QINilpotent.PaperII.Higher
