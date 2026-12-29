module

public import QINilpotent.PaperI.AuditChoiceGauge.Centred
public import QINilpotent.PaperI.ChoiceMark.Intrinsic
public import QINilpotent.PaperI.Compatible.Simultaneous

/-! Paper I, intro:choices. An intrinsic entry specified by the actual transformed velocity, independently of the representative of each scalar field. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
    [FiniteDimensional ℝ L]
    {M : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M] [LieModule.IsNilpotent M M]
    {I : LieIdeal ℝ M} {θ : L → Ω → M} {k k' : Entry e S (L →ₗ[ℝ] M ⧸ third I)}
    {hs : Stationary S} {law : smoothLaw e}

/-- The standard representatives of the first two layers are used to define
the entry. Any splitting gives the same reading on common cuts. -/
def Intrinsic (hs : Stationary S) (law : smoothLaw e) (I : LieIdeal ℝ M)
    (θ : L → Ω → M) (k : Entry e S (L →ₗ[ℝ] M ⧸ third I)) : Prop :=
  ∃ ψ : L →ₗ[ℝ] Values M (Hilbert μ), (∀ a, θ a =ᵐ[μ] rep (ψ a)) ∧
    ∃ (mc : MC e S ψ) (hn : Attains I ψ),
      k = intrinsic hs law mc hn (Piece.standard (second_le I)) (Piece.standard (third_le I))

theorem Intrinsic.unique (h : Intrinsic hs law I θ k) (h' : Intrinsic hs law I θ k') :
    k = k' := by
  obtain ⟨ψ,hψ,m,n,rfl⟩ := h
  obtain ⟨χ,hχ,m',n',rfl⟩ := h'
  have he : ψ = χ := LinearMap.ext fun a => LinearMap.ext fun l => Lp.ext
    ((((rep_real (ψ a)).congr (hψ a).symm) l).trans
      (((rep_real (χ a)).congr (hχ a).symm) l).symm)
  subst χ
  rfl

theorem Intrinsic.equations
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (X : Piece I (second I) U) (Y : Piece (second I) (third I) V)
    (h : Intrinsic hs law I θ k) (hP : ScalarCuts e S P)
    (Λ : Dual ℝ (ℕ → ℝ)) (B : L →ₗ[ℝ] M) :
    ∃ (ψ : L →ₗ[ℝ] Values M (Hilbert μ)) (mc : MC e S ψ) (hn : Attains I ψ),
      (∀ a, θ a =ᵐ[μ] rep (ψ a)) ∧
      ((third I).mkQ.toLinearMap.comp B = k.value hP.space Λ ↔
        mc.Matches hs law hn X Y (hP.common hs law) Λ B) := by
  obtain ⟨ψ,hψ,m,n,rfl⟩ := h
  refine ⟨ψ,m,n,hψ,?_⟩
  rw [← intrinsic_iff hs law m n _ _ (hP.common hs law)]
  exact ⟨fun h => h.enlarge hs law m n _ _ _ (le_refl I) X Y Λ n,
    fun h => h.enlarge hs law m n X Y _ (le_refl I) _ _ Λ n⟩

end QINilpotent.PaperI.Choices
