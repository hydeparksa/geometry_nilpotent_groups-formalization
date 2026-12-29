module

public import QINilpotent.PaperII.ActualWeights.Support

/-! The horizontal layer in the orthogonal model and the occurrence of its highest multidegree. -/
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

noncomputable def embed (_s : Spectrum d m) := m.map.symm.toLinearMap.comp i

theorem on_embed (x : V) : m.map (s₀.embed x) = i x := m.map.apply_symm_apply _

theorem embed_injective : Function.Injective s₀.embed := m.map.symm.injective.comp H.injective

theorem initial {z : W} : z ∈ s₀.level 0 ↔ ∃ x ∈ d.face, s₀.embed x = z := by
  rw [s₀.mem_level,stratum]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,x.property,m.map.injective ((s₀.on_embed _).trans h)⟩
  rintro ⟨x,k,rfl⟩
  exact ⟨⟨x,k⟩,(s₀.on_embed _).symm⟩

theorem on_first (u : X ∈ alg (fullGroup H.horizontal)) (x : V) :
    m.ρ.d X (s₀.embed x) = s₀.embed (X x) := by
  apply m.map.injective
  rw [s₀.on_embed,← m.first u]
  rfl

theorem enter (t : x ∈ hSpace T μ) : s₀.embed x ∈ s₀.fibre (Serre.unit none) := by
  apply s₀.identify (n := 0) (by simp [Serre.unit]) (s₀.initial.mpr ⟨x,start_le _ _ t,rfl⟩)
  apply mem_weight_rep.mpr
  intro Z
  rw [s₀.on_first (d.torus.le Z.property),mem_hSpace.mp t Z,map_smul]
  simp [Listing.character,Listing.loss,Listing.combination,Serre.unit]

theorem origin : s₀.present (Serre.unit none) := by
  obtain ⟨x,h,k⟩ := mem_weights.mp d.highest.occurs
  exact ⟨by simp [Serre.unit],(Submodule.ne_bot_iff _).mpr
    ⟨_,s₀.enter h,fun p => k (s₀.embed_injective (p.trans (map_zero _).symm))⟩⟩

theorem nonzero_level (h : s₀.level n ≠ ⊥) : ∃ a, a none = (n:ℤ)+1 ∧ s₀.present a := by
  by_contra! p
  apply h
  refine bot_unique (s₀.level_le ?_)
  exact fun a k t => (p a k ⟨by omega,t⟩).elim

end Spectrum

end QINilpotent.PaperII.Higher
