module

public import QINilpotent.PaperI.RelativeGauge.Constant

/-! Ergodicity and descent through the central filtration give constancy in the common quotient. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (r : F.Acts S)
variable (hS : Stationary S) (hN : d.ideal N)
    (hx : Gauge e r.spatial x) (hy : Gauge e r.spatial y)
    (s : F.Twisted e x α) (t : F.Twisted e y β)
    (hα : Concentrated N α) (hβ : Concentrated N β)

include r hS hN s t hα hβ D

theorem Twisted.constant {z : Ω → M} (hz : HasMoments μ z)
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (y ω)) {p : Values M (Hilbert μ)}
    (hp : Realises p z) : ∀ᵐ ω ∂μ, z ω - mean μ p ∈ N := by
  obtain ⟨Q⟩ := split_exists D
  have step (i : ℕ) : ∀ᵐ ω ∂μ, z ω - mean μ p ∈ N ⊔ D.stage i := by
    induction i with
    | zero => simp [D.start]
    | succ i ih =>
      apply constant_mod (T := r.spatial) (e := e) hS hp
      intro a
      refine ⟨_,d.ad (mean μ p) (mean μ (α a)) +
        d.psi (mean μ p) (mean μ (β a) - mean μ (α a)),s.between D Q t hz ez a,?_⟩
      filter_upwards [ih,hα a,hβ a] with ω hw ha hb
      exact between_mod D hN ha hw hb
  simpa only [D.stop,sup_bot_eq] using step m

include hx hy in
theorem Twisted.constant_exists :
    ∃ c : M, ∀ᵐ ω ∂μ, d.relative (x ω) (y ω) - c ∈ N := by
  obtain ⟨Q⟩ := split_exists D
  have hz := (hx.relative Q hy).poly.all
  obtain ⟨p,hp⟩ := (realise _ (fun f => hz.linear f 2 (by simp))).exists
  exact ⟨mean μ p,s.constant D r hS hN t hα hβ hz (ae_eq_refl _) hp⟩

end Cocycle

end QINilpotent.PaperI.Scaling
