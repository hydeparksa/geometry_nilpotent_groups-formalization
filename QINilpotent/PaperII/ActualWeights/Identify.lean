module

public import QINilpotent.PaperII.ActualWeights.Fibres

/-! Orthogonality identifies a multigraded image with the entire simultaneous eigenspace in its layer. -/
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
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem character (k : 0 < a none) (h : z ∈ s₀.fibre a) :
    z ∈ weight (m.ρ.axis T) (d.character a) := by
  apply mem_weight_rep.mpr
  intro Z
  apply m.map.injective
  have t := s₀.eigen k (s₀.mem_fibre.mp h) Z
  rw [Model.infinitesimal,LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,m.map.symm_apply_apply] at t
  rw [map_smul]
  exact t

theorem perpendicular (k : 0 < a none) (e : a none = b none) (n : a ≠ b)
    (u : z ∈ s₀.fibre a) (v : w ∈ s₀.fibre b) : ⟪z,w⟫ = 0 :=
  Rep.orthogonal_weights d.torus (d.distinct e n) (s₀.character k u)
    (s₀.character (k.trans_eq e) v)

theorem identify (e : a none = (n:ℤ)+1) (u : z ∈ s₀.level n)
    (v : z ∈ weight (m.ρ.axis T) (d.character a)) : z ∈ s₀.fibre a := by
  have p : 0 < a none := by omega
  have t : z ∈ s₀.fibre a ⊔ (s₀.fibre a)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    trivial
  obtain ⟨x,h,y,k,rfl⟩ := Submodule.mem_sup.mp t
  have g : y ∈ s₀.level n := ((s₀.level n).add_mem_iff_right (s₀.in_level e h)).mp u
  have b : y ∈ weight (m.ρ.axis T) (d.character a) :=
    (Submodule.add_mem_iff_right _ (s₀.character p h)).mp v
  have o : s₀.level n ≤ (ℝ ∙ y)ᗮ := by
    refine s₀.level_le ?_
    intro l w _ r m
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    by_cases q : a = l
    · subst l; rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp k _ m
    exact Rep.orthogonal_weights d.torus (d.distinct (e.trans w.symm) q) b
      (s₀.character (by omega) m)
  have f : y = 0 := inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp (o g) y (Submodule.mem_span_singleton_self _))
  rwa [f,add_zero]

end Spectrum

end QINilpotent.PaperII.Higher
