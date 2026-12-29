module

public import QINilpotent.PaperII.ActualWeights.Identify

/-! Every horizontal endomorphism preserving a face acts on each stratum by its derivative. -/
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

theorem stable (p : X ∈ alg (fullGroup H.horizontal)) (h : X ∈ preserving d.face)
    (u : z ∈ s₀.level n) : m.ρ.d X z ∈ s₀.level n := by
  let v := i.comp d.face.subtype
  have t (j : ℕ) : stratum e v j ≤ (stratum e v j).comap (m.infinitesimal X) := by
    induction j with
    | zero =>
      rw [stratum]
      rintro _ ⟨x,rfl⟩
      change m.infinitesimal X (i x.val) ∈ v.range
      rw [m.first p]
      exact ⟨⟨_,h _ x.property⟩,rfl⟩
    | succ j ih =>
      rw [stratum]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,k,rfl⟩
      change m.infinitesimal X (e.ad (i x.val) y) ∈ stratum e v (j+1)
      rw [m.bracket p]
      exact Submodule.add_mem _ (mem_next_stratum (i := v) ⟨_,h _ x.property⟩ k)
        (mem_next_stratum x (ih k))
  have b : m.infinitesimal X (m.map z) ∈ stratum e v n := t n (s₀.mem_level.mp u)
  rw [Model.infinitesimal,LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,m.map.symm_apply_apply] at b
  exact b

end Spectrum

end QINilpotent.PaperII.Higher
