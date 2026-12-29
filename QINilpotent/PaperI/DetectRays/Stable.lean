module

public import QINilpotent.PaperI.DetectRays.Ray
public import QINilpotent.PaperI.DetectRays.Derived

/-! A scalar ordinary reading which has small chord differences on a lift of each stable first direction must vanish on the stable space. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)

variable (R : Parallel e (h.rho hS law hn V).rows) (strong : S.Strong)
variable {c : ℕ} (C : CentralFiltration e c) (b : FirstMap e (avg ψ) N)
    (T₀ : Spatial S) (f : Dual ℝ U) (mom : ∀ a l, PolyMoments μ (eta V.p ψ a l))
variable {X Y : L}
variable (l : Dual ℝ H) (kill : ∀ a b : H, l ⁅a,b⁆ = 0)

include kill

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ U] [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] in
theorem scalar_annihilates (A : L →ₗ[ℝ] H) :
    l.comp V.s ∈ (actionRange A V).dualAnnihilator := by
  have he : actionRange A V ≤ LinearMap.ker (l.comp V.s) := by
    refine iSup_le fun a x hx => ?_
    obtain ⟨v,rfl⟩ := hx
    exact action_zero A V l kill a v
  exact (Submodule.mem_dualAnnihilator _).mpr fun _ hx => he hx

include hS law h hn V hP strong R T₀ mom C b in
theorem stable_vanishes
    (rays : ∀ X ∈ FirstMap.over (avg ψ) V (stable (residual S ψ V C b)),
      ∃ Y ∈ FirstMap.inner (avg ψ) N, X-Y ∈ series C 1 ∧
        ChordSmall μ (fun r => ⇑(Scalar.integral e S ((fluct.comp ψ).flip l) (e.exp (r • Y)))))
    (u : U) (hu : u ∈ stable (residual S ψ V C b)) : l (V.s u) = 0 := by
  let E := stable (residual S ψ V C b)
  let f := l.comp V.s
  have gain : GainOn (b.DOver V C E) (errorSize V f e S ψ) := by
    apply error_gain hS law h hn V hP R strong C b T₀ f mom
    intro X hx
    obtain ⟨Y,hy,hd,ch⟩ := rays X hx
    let α := (eta V.p ψ).flip f
    have hm : ∀ a, PolyMoments μ (α a) := fun a => mom a f
    have len := scalar_length T₀ strong hm (error_additive hS law h hn V hP R strong f
      (scalar_annihilates V l kill (avg ψ))) ⊤
    apply derived_gain len C (scalar_ray T₀ strong hm) hd
    apply inner_gain_of_chord hS law h hn V hP R strong C b T₀ f mom hy
    simp_rw [show (eta V.p ψ).flip f = _ from scalar_row V hn l kill]
    exact ch
  have hr : u ∈ residual S ψ V C b E := by
    change u ∈ residual S ψ V C b (stable _)
    rw [stable_fixed (residual_mono (S := S) V C b)]
    exact hu
  exact mem_remaining.mp hr f gain

end QINilpotent.PaperI.Geometry
