module

public import QINilpotent.PaperII.Opposite.Pairing

/-! A singular form is detected on the highest line paired with its opposite. The second-layer forms vanish. -/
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
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem from_opposite (f : Frame (fullGroup H.horizontal) Y μ x) (h : s₀.singular z)
    (j : a none = (n:ℤ)+2) (u : z ∈ s₀.fibre a)
    (p : ∀ w ∈ s₀.fibre (a - Serre.unit none), ⟪s₀.product (s₀.embed x) w,z⟫ = 0) :
    z = 0 := by
  refine s₀.from_top f h (n := n) (s₀.in_level (by omega) u) ?_
  have t : s₀.level n ≤ (ℝ ∙ z)ᗮ.comap (s₀.product (s₀.embed x)) := by
    refine s₀.level_le ?_
    intro b k _ w m
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    by_cases v : b = a - Serre.unit none
    · exact p w (v ▸ m)
    have r : Serre.unit none + b ≠ a := fun e => v (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e))
    have l : (Serre.unit none + b : Option ι → ℤ) none = a none := by simp [Serre.unit,j,k]; omega
    exact s₀.perpendicular (by rw [l]; omega) l r
      (s₀.product_fibre (by simp [Serre.unit]) (by omega) (s₀.enter f.top) m) u
  exact fun w b => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (t b)

theorem second_singular (f : Frame (fullGroup H.horizontal) Y μ x) (h : s₀.singular z)
    (j : a none = 2) (u : z ∈ s₀.fibre a) (p : Opposite d.matrix a) : z = 0 := by
  obtain ⟨r,t,g⟩ := p
  have v := s₀.endpoint t (s₀.enter f.top)
    (fun e => f.nonzero (s₀.embed_injective (e.trans (map_zero _).symm)))
  have l := s₀.line_of_real ⟨by rw [t.first]; decide,(Submodule.ne_bot_iff _).mpr ⟨_,v.1,v.2⟩⟩ t.real
  refine s₀.from_opposite f h (n := 0) j u ?_
  intro w k
  obtain ⟨c,e⟩ := exists_smul_eq_of_finrank_eq_one l
    (x := (⟨_,v.1⟩ : s₀.fibre (a - Serre.unit none)))
    (fun b => v.2 (congrArg Subtype.val b)) ⟨w,k⟩
  have q : c • s₀.along r (s₀.embed x) = w := congrArg Subtype.val e
  rw [← q,map_smul,real_inner_smul_left,s₀.palindrome h g,mul_zero]

end Spectrum

end QINilpotent.PaperII.Higher
