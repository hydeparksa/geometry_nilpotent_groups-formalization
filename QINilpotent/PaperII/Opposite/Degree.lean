module

public import QINilpotent.PaperII.Opposite.Product

/-! Multiplication adds multidegrees and spans the next level. -/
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

theorem product_level (h : z ∈ s₀.level n) (k : w ∈ s₀.level j) :
    s₀.product z w ∈ s₀.level (n+j+1) := by
  rw [s₀.mem_level,s₀.on_product]
  exact ad_stratum H.smooth (s₀.mem_level.mp h) (s₀.mem_level.mp k)

theorem product_fibre (p : 0 < a none) (q : 0 < b none)
    (h : z ∈ s₀.fibre a) (k : w ∈ s₀.fibre b) :
    s₀.product z w ∈ s₀.fibre (a+b) := by
  obtain ⟨n,f⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  obtain ⟨j,g⟩ : ∃ j : ℕ, b none = (j:ℤ)+1 := ⟨(b none-1).toNat,by omega⟩
  refine s₀.identify (by rw [Pi.add_apply]; omega)
    (s₀.product_level (s₀.in_level f h) (s₀.in_level g k)) ?_
  apply mem_weight_rep.mpr
  intro Z
  rw [s₀.product_rule (d.torus.le Z.property),mem_weight_rep.mp (s₀.character p h) Z,
    mem_weight_rep.mp (s₀.character q k) Z,map_smul,LinearMap.smul_apply,map_smul,
    d.add,LinearMap.add_apply,add_smul]

theorem next_le (g : ∀ z ∈ s₀.level 0, ∀ w ∈ s₀.level n, s₀.product z w ∈ P) :
    s₀.level (n+1) ≤ P := by
  have t : stratum e (i.comp d.face.subtype) (n+1) ≤ P.comap m.map.symm.toLinearMap := by
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,h,rfl⟩
    have r := g _ (s₀.initial.mpr ⟨x,x.property,rfl⟩) (m.map.symm y)
      (s₀.mem_level.mpr (by rw [m.map.apply_symm_apply]; exact h))
    have l := s₀.on_product (s₀.embed x) (m.map.symm y)
    rw [s₀.on_embed,m.map.apply_symm_apply] at l
    rw [m.map.eq_symm_apply.mpr l] at r
    exact r
  intro z h
  have k : m.map.symm (m.map z) ∈ P := t (s₀.mem_level.mp h)
  rwa [m.map.symm_apply_apply] at k

end Spectrum

end QINilpotent.PaperII.Higher
