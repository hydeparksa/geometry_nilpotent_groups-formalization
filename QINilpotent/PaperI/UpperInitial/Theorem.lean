module

public import QINilpotent.PaperI.UpperInitial.Gain

/-! Choosing the actual lifts of all letters. No generation condition is put on their images. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {ι κ Λ : Type} [Fintype ι] [DecidableEq ι]

include C h mom in
theorem lifts (T : Triple U ℝ) (A : Diagonal T ι)
    (τ : U →ₗ[ℝ] Dual ℝ U) (P : Plan A τ κ Λ) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
    let b := h.firstMap D C I hn
    let F₀ := residual S θ V C b
    let w := fun l => errorSize V l e S θ
    HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common) w →
    P.K = F₀ T.first → Isotropic F₀ T τ →
    ∃ (X : Axis ι κ Λ → L) (γ : ℝ), (∀ j, X j ∈ FirstMap.inner (avg θ) I) ∧
      (∀ j, V.p (avg θ (X j)) = P.mark j) ∧ γ ∈ Ico (0:ℝ) 1 ∧
      Initial P (price e X w) γ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn b F₀ w rate eq iso
  have B := inner_bounds (D := D) C h mom I V hn
  have lift (j : Axis ι κ Λ) : ∃ X ∈ FirstMap.inner (avg θ) I, V.p (avg θ X) = P.mark j := by
    obtain ⟨x,hx⟩ := b.marking_onto V (P.mark j)
    exact ⟨x,x.property,hx⟩
  choose X hx mx using lift
  have over (N : Submodule ℝ U) (j) (hj : P.mark j ∈ N) (s l) (hs : 0 ≤ s)
      (g : PowerOn (b.DOver V C N) (w l) s) : RayPower e (w l) (X j) s :=
    g.ray (C.exp_mem (b.over_closed V N)) ⟨hx j,show V.p (avg θ (X j)) ∈ N from (mx j).symm ▸ hj⟩ hs
  have gain (N : Submodule ℝ U) : ModGain (b.DOver V C N) w (F₀ N) :=
    (B.rows.restrict (show b.DOver V C N ≤ b.D C from fun _ hg => hg.1)).remaining_gain
  obtain ⟨γ,hg,r⟩ := initial_of_isotropic (P := P) (X := X) (w := w)
    (fun l _ => B.raw l _) rate (fun j _ _ hs g => g.ray (b.exp_mem C) (hx j) hs)
    over gain eq iso
  exact ⟨X,γ,hx,mx,hg,r⟩

end QINilpotent.PaperI.Upper
