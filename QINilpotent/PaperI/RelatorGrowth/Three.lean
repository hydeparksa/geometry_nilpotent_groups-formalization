module

public import QINilpotent.PaperI.RelatorGrowth.Bound

/-! The first, second and selected higher readings at the same endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}

variable {U : Submodule ℝ T} {J : Subgroup A} {K : Subgroup R}
    (mJ : a.matches J U)
    (Y : Split (restrict P mJ))
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (q : M →ₗ[ℝ] Z)
    (hc : OnCompacts μ F.b)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {u : G →* A} (hu : Continuous u) (into : ∀ g, u g ∈ J)
variable {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (p₁ : W₁ →ₗ[ℝ] V₁) (p₂ : W₂ →ₗ[ℝ] V₂)

structure RelatorPowers (e : ExpChart G L) (D : Submodule ℝ L) (j : ℕ)
    (F : Cocycle μ A d) (u : G →* A) (ℓ₁ : M →ₗ[ℝ] V₁) (ℓ₂ : M →ₗ[ℝ] V₂)
    (q : M →ₗ[ℝ] Z) : Prop where
  first : CubicBound μ D (3*(1:ℝ)/(j+1 : ℝ)) (fun y ω => ℓ₁ (F.b (u (e.exp y)) ω))
  second : CubicBound μ D (3*(2:ℝ)/(j+1 : ℝ)) (fun y ω => ℓ₂ (F.b (u (e.exp y)) ω))
  top : CubicBound μ D (3*(j:ℝ)/(j+1 : ℝ)) (fun y ω => q (F.b (u (e.exp y)) ω))

include hc Y in
theorem three_bounds {j : ℕ} {D : Submodule ℝ L}
    (deep : ∀ y ∈ D, innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) j) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule) (X : Split (restrict Q mK)),
      Cocycle.InnerComparison mJ mK P Q Y X F θ →
    ∀ (V : Piece I (second I) W₁) (W : Piece (second I) (third I) W₂),
      (∀ v ∈ series (restrict Q mK) j, q v.val = 0) →
      RelatorPowers e D j F u (p₁.comp V.p) (p₂.comp (read₂ V W)) q := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I mK X s V W k
  obtain ⟨_,h₁,h₂,_⟩ := matched_layers Q I mK
  refine ⟨?_,?_,relator_bound Q P mJ mK Y X s q hc hu into k deep⟩
  · have h : ∀ v ∈ series (restrict Q mK) 1, (p₁.comp V.p) v.val = 0 := by
      intro v hv
      rw [LinearMap.comp_apply,V.kill v.val (h₁.le (Submodule.mem_map_of_mem hv)),map_zero]
    simpa only [Nat.cast_one] using relator_bound Q P mJ mK Y X s _ hc hu into h deep
  · have h : ∀ v ∈ series (restrict Q mK) 2, (p₂.comp (read₂ V W)) v.val = 0 := by
      intro v hv
      rw [LinearMap.comp_apply,read₂_kill V W (x := v.val) (h₂.le (Submodule.mem_map_of_mem hv)),map_zero]
    simpa only [Nat.cast_ofNat] using relator_bound Q P mJ mK Y X s _ hc hu into h deep

end QINilpotent.PaperI.Geometry
