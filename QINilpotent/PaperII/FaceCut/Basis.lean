module

public import QINilpotent.PaperII.FaceCut.Orthogonal

/-! A basis of the positive space indexed by the selected weights. The boundary calculation will use its own ordered basis. -/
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
    {s₀ : Spectrum d m}
namespace Selection
variable (v₀ : Selection s₀ p F₀)
include v₀

theorem active (a : F₀) : s₀.present a.val := ((v₀.mem _).mp a.property).1

theorem included (a : F₀) : s₀.space a.val ≤ d.plus p :=
  s₀.in_plus (v₀.active a).1 ((v₀.mem _).mp a.property).2

theorem basis :
    ∃ b : Basis F₀ ℝ (d.plus p), ∀ a, (b a : L) ∈ s₀.space a.val := by
  choose z hz nz using fun a : F₀ => (Submodule.ne_bot_iff _).mp (v₀.active a).2
  let v : F₀ → d.plus p :=
    fun a => ⟨m.map (z a),v₀.included a (s₀.mem_fibre.mp (hz a))⟩
  have ind : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp (m.map.symm.toLinearMap.comp (d.plus p).subtype) ?_
    have t : m.map.symm.toLinearMap.comp (d.plus p).subtype ∘ v = z :=
      funext fun a => m.map.symm_apply_apply _
    rw [t]
    exact linearIndependent_of_ne_zero_of_inner_eq_zero nz fun a b n =>
      s₀.orthogonal (v₀.active a).1 (v₀.active b).1 (Subtype.val_injective.ne n) (hz a) (hz b)
  have gen : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← Submodule.map_le_map_iff_of_injective (d.plus p).subtype_injective,
      Submodule.map_subtype_top,← Submodule.span_image]
    refine s₀.span_plus ?_
    intro a k g
    let j : F₀ := ⟨a,(v₀.mem _).mpr ⟨k,g⟩⟩
    have line : ℝ ∙ (v j : L) = s₀.space a := by
      refine Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (s₀.mem_fibre.mp (hz j))) ?_
      rw [← s₀.dim,s₀.line_of_real k (v₀.real a j.property),finrank_span_singleton]
      exact fun h => nz j (m.map.injective (h.trans (map_zero _).symm))
    rw [← line,Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨_,⟨j,rfl⟩,rfl⟩
  exact ⟨Basis.mk ind gen,fun a => by rw [Basis.mk_apply]; exact s₀.mem_fibre.mp (hz a)⟩

theorem size : finrank ℝ (d.plus p) = F₀.card := by
  obtain ⟨b,_⟩ := v₀.basis
  rw [finrank_eq_card_basis b,Fintype.card_coe]

end Selection

end QINilpotent.PaperII.Higher
