module

public import QINilpotent.PaperII.Opposite.Endpoint

/-! Transfer the Lie bracket to the orthogonal model and differentiate the action. -/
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

noncomputable def product (_s : Spectrum d m) : W →ₗ[ℝ] W →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ (fun z w => m.map.symm (e.ad (m.map z) (m.map w)))
    (by intros; rw [map_add,map_add,add_apply,map_add])
    (by intros; rw [map_smul,map_smul,smul_apply,map_smul])
    (by intros; rw [map_add,map_add,map_add])
    (by intros; rw [map_smul,map_smul,map_smul])

theorem on_product (z w : W) : m.map (s₀.product z w) = e.ad (m.map z) (m.map w) :=
  m.map.apply_symm_apply _

theorem alternating (z : W) : s₀.product z z = 0 := by
  apply m.map.injective
  rw [s₀.on_product,ExpChart.ad_self H.smooth,map_zero]

theorem skew (z w : W) : s₀.product z w = -s₀.product w z := by
  apply m.map.injective
  rw [map_neg,s₀.on_product,s₀.on_product,ExpChart.ad_skew H.smooth]

omit s₀ in
theorem intertwined (m : Model H W) (X : V →L[ℝ] V) (z : W) :
    m.map (m.ρ.d X z) = m.infinitesimal X (m.map z) := by
  rw [Model.infinitesimal,LinearEquiv.conj_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,m.map.symm_apply_apply]
  rfl

theorem product_rule (p : X ∈ alg (fullGroup H.horizontal)) (z w : W) :
    m.ρ.d X (s₀.product z w) =
      s₀.product (m.ρ.d X z) w + s₀.product z (m.ρ.d X w) := by
  let _ := ExpChart.lieRing H.smooth
  let _ := ExpChart.lieAlgebra H.smooth
  obtain ⟨B,_,b⟩ := RankOne.derivation m p
  apply m.map.injective
  rw [map_add,s₀.on_product,s₀.on_product,intertwined,intertwined,intertwined,s₀.on_product,← b]
  have v := B.leibniz' (m.map z) (m.map w)
  rw [sub_eq_add_neg,lie_skew,add_comm] at v
  exact v

end Spectrum

end QINilpotent.PaperII.Higher
