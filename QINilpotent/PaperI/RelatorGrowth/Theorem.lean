module

public import QINilpotent.PaperI.RelatorGrowth.Three

/-! Paper I §7, le:cubicrel. The outer limit comes from cubic_reading. For the fourth layer the third reading must already vanish on every cubic. -/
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
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
variable {u : G →* A} (hu : Continuous u) (into : ∀ g, u g ∈ J)
    (hc : OnCompacts μ F.b) (q₃ : L →ₗ[ℝ] Z)
variable {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (p₁ : W₁ →ₗ[ℝ] V₁) (p₂ : W₂ →ₗ[ℝ] V₂)

noncomputable def relators (e : ExpChart G L) (i : V →ₗ[ℝ] L) (q₃ : L →ₗ[ℝ] Z) :=
  stratum e i 2 ⊓ LinearMap.ker q₃

include hc

include H in
theorem le_cubicrel_third :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule) (X : Split (restrict Q mK)),
      Cocycle.InnerComparison mJ mK P Q Y X F θ →
    ∀ (A₁ : Piece I (second I) W₁) (A₂ : Piece (second I) (third I) W₂)
      (q : Piece (third I) (fourth I) Z),
      (∀ y ∈ stratum e i 2, RayReading μ 3
        (fun t ω => q.p (F.b (u (e.exp (t • y))) ω)) (q₃ y)) →
      (∀ y ∈ relators e i q₃, innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 3) ∧
      RelatorPowers e (relators e i q₃) 3 F u (p₁.comp A₁.p)
        (p₂.comp (read₂ A₁ A₂)) q.p := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I mK X s A₁ A₂ q read
  have deep : ∀ y ∈ relators e i q₃,
      innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 3 := by
    intro y hy
    apply cubic_third Q P mJ Y H hu into hy.1 I mK X s q
    have r := read y hy.1
    rwa [show q₃ y = 0 from hy.2] at r
  obtain ⟨_,_,_,a₃,_⟩ := matched_layers Q I mK
  refine ⟨deep,three_bounds Q P mJ Y q.p hc hu into p₁ p₂ deep I mK X s A₁ A₂ ?_⟩
  exact fun v hv => q.kill _ (a₃.le (Submodule.mem_map_of_mem hv))

theorem le_cubicrel_fourth
    (old : ∀ y ∈ stratum e i 2,
      innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 3) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule) (X : Split (restrict Q mK)),
      Cocycle.InnerComparison mJ mK P Q Y X F θ →
    ∀ (A₁ : Piece I (second I) W₁) (A₂ : Piece (second I) (third I) W₂)
      (q : Piece (fourth I) (fifth I) Z),
      (∀ y ∈ stratum e i 2, RayReading μ 3
        (fun t ω => q.p (F.b (u (e.exp (t • y))) ω)) (q₃ y)) →
      (∀ y ∈ relators e i q₃, innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 4) ∧
      RelatorPowers e (relators e i q₃) 4 F u (p₁.comp A₁.p)
        (p₂.comp (read₂ A₁ A₂)) q.p := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I mK X s A₁ A₂ q read
  have deep : ∀ y ∈ relators e i q₃,
      innerMap (e := e) P mJ hu into y ∈ series (restrict P mJ) 4 := by
    intro y hy
    apply cubic_fourth Q P mJ Y hu into (old y hy.1) I mK X s q
    have r := read y hy.1
    rwa [show q₃ y = 0 from hy.2] at r
  obtain ⟨_,_,_,_,a₄⟩ := matched_layers Q I mK
  refine ⟨deep,three_bounds Q P mJ Y q.p hc hu into p₁ p₂ deep I mK X s A₁ A₂ ?_⟩
  exact fun v hv => q.kill _ (a₄.le (Submodule.mem_map_of_mem hv))

end QINilpotent.PaperI.Geometry
