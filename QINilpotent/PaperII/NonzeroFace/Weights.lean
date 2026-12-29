module

public import QINilpotent.PaperII.NonzeroFace.Full

/-! Recover horizontal weights and commutation from the actual multigraded fibres. -/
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

theorem horizontal_weight (p : a none = 1) (u : s₀.present a) :
    μ - d.loss a ∈ hWeights T := by
  obtain ⟨z,h,t⟩ := (Submodule.ne_bot_iff _).mp u.2
  obtain ⟨x,_,rfl⟩ := s₀.initial.mp (s₀.in_level (n := 0) p h)
  apply mem_weights.mpr
  refine ⟨x,mem_hSpace.mpr ?_,fun k => t (by rw [k,map_zero])⟩
  intro Z
  apply s₀.embed_injective
  rw [← s₀.on_first (d.torus.le Z.property),mem_weight_rep.mp (s₀.character u.1 h),
    Listing.character,p,Int.cast_one,one_smul,map_smul]

theorem commutes_of_zero (h : s₀.level 1 = ⊥) : Path.Commutes e i d.face := by
  intro x u y v
  have t := s₀.product_level (s₀.initial.mpr ⟨x,u,rfl⟩) (s₀.initial.mpr ⟨y,v,rfl⟩)
  have g : s₀.product (s₀.embed x) (s₀.embed y) = 0 := h.le t
  rw [← s₀.on_embed x,← s₀.on_embed y,← s₀.on_product,g,map_zero]

end Spectrum

end QINilpotent.PaperII.Higher
