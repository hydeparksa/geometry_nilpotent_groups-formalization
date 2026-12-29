module

public import QINilpotent.PaperII.ZeroGram.Angles

/-! The simple neighbours give a basis of the zero-weight space whenever no invariant vector survives. -/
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
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀
variable (p : Profile d.matrix s₀.present a R₁) (g : Neighbours R₁ N₁)

omit s₀ in
theorem span_criterion {P Q : Submodule ℝ W} (k : P ≤ Q)
    (h : ∀ z ∈ Q, z ∈ Pᗮ → z = 0) : Q = P := by
  apply le_antisymm _ k
  intro z t
  have v : z ∈ P ⊔ Pᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨x,b,y,l,rfl⟩ := Submodule.mem_sup.mp v
  rwa [h y ((Q.add_mem_iff_right (k b)).mp t) l,add_zero]

include p g

theorem zero_dimension (u : s₀.Detected a) :
    finrank ℝ (s₀.fibre a) = N₁.card := by
  choose v h e using fun o : N₁ => s₀.vector p g o.property
  let b := fun o : N₁ => s₀.down o.val (v o)
  have i : LinearIndependent ℝ b :=
    Gram.independent (β := fun o : N₁ => d.root o.val) (Y := Y)
      (fun o => (d.node o.val).1.1) (fun o => s₀.diagonal_inner p g (h o) (e o))
      (fun o l r => s₀.off_inner p g (Subtype.val_injective.ne r) (h o) (e o) (h l) (e l))
  let P := Submodule.span ℝ (Set.range b)
  have k : P ≤ s₀.fibre a := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨o,rfl⟩
    exact (sub_add_cancel a _ : a - Serre.unit (some o.val) + Serre.unit (some o.val) = a) ▸
      s₀.shift_down (s₀.pos_near p o.val) (h o) o.val
  have g₁ : s₀.fibre a = P := by
    refine span_criterion k ?_
    intro z t r
    apply u _ t
    intro o
    have q := s₀.shift_up p.height t o
    by_cases m : o ∈ N₁
    · let j : N₁ := ⟨o,m⟩
      have l : v j ≠ 0 := by
        intro c
        have f := e j
        rw [c,norm_zero,zero_pow (by decide : 2 ≠ 0)] at f
        exact (factor_pos (d.ne _)).ne f
      obtain ⟨d₀,f⟩ := exists_smul_eq_of_finrank_eq_one (s₀.simple_line p g m)
        (x := (⟨v j,h j⟩ : s₀.fibre (a - Serre.unit (some o))))
        (fun a => l (congrArg Subtype.val a)) ⟨_,q⟩
      have a₁ : d₀ • v j = ((s₀.down o)†) z := congrArg Subtype.val f
      have a₂ : ⟪s₀.down o (v j),z⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp r (b j) (Submodule.subset_span (mem_range_self j))
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← a₁,real_inner_smul_left,a₁,ContinuousLinearMap.adjoint_inner_right,a₂,mul_zero]
    exact s₀.absent (s₀.pos_near p o) (mt (p.near g o).mp m) q
  rw [g₁]
  exact (finrank_span_eq_card i).trans (Fintype.card_coe _)

end Spectrum

end QINilpotent.PaperII.Higher
