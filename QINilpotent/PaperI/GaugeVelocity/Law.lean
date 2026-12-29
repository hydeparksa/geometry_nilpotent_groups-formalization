module

public import QINilpotent.PaperI.GaugeVelocity.Fields

/-! Existence and uniqueness of the transformed field and agreement with the logarithmic derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (r : F.Acts S)
variable {b : Values M (Hilbert μ)} (hb : HasMoments μ (rep b))
variable (v : F.Velocity e θ) (strong : S.Strong) {δ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (hd : ∀ a f, S.HasD e a (b f) (δ a f)) (hm : ∀ a, HasMoments μ (rep (δ a)))

include v strong hd hm

theorem Velocity.exists_gauged (Q : Split D) (r : F.Acts S) (hb : HasMoments μ (rep b)) :
    ∃! ψ : L →ₗ[ℝ] Values M (Hilbert μ), ∀ a, Gauged d b (δ a) (θ a) (ψ a) := by
  let z (a : L) (ω : Ω) := gauge d (rep b ω) (rep (δ a) ω) (rep (θ a) ω)
  have add (a c : L) : z (a+c) =ᵐ[μ] fun ω => z a ω + z c ω := by
    filter_upwards [rep_sum δ a c,rep_sum θ a c] with ω x y
    simp only [z,Mark.gauge,x,y]
    simp only [map_add]
    abel
  have smul (t : ℝ) (a : L) : z (t • a) =ᵐ[μ] fun ω => t • z a ω := by
    filter_upwards [rep_scale δ t a,rep_scale θ t a] with ω x y
    simp only [z,Mark.gauge,x,y]
    simp only [map_smul,smul_add]
  obtain ⟨ψ,hψ,kψ⟩ := fields (x := z) (v.gauge_moments strong hd hm Q r hb) add smul
  refine ⟨ψ,fun a => (rep_real _).unique (hψ a),fun φ hφ => ?_⟩
  exact kψ φ fun a => (rep_real _).congr (hφ a)

theorem Velocity.changed {ψ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (h : ∀ a, Gauged d b (δ a) (θ a) (ψ a)) :
    (r.change Q hb).Velocity e ψ :=
  fun a => (v.change_rate Q r hb strong hd hm a).congr (fun _ => ae_eq_refl _)
    (ae_eq_refl _) (EventuallyEq.symm (h a))

end Cocycle

end QINilpotent.PaperI.Scaling
