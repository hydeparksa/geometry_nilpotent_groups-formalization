module

public import QINilpotent.PaperI.RelativeSecond.First

/-! Both first errors enter symmetrically in the mean change. Their product is represented by a difference of known L² fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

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
variable (hN : d.ideal N)
    (s : F.Twisted e x α) (t : F.Twisted e y β) (hα : Concentrated N α)
    {z : Ω → M} (hz : HasMoments μ z)
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (y ω)) (hn : ∀ᵐ ω ∂μ, z ω ∈ N)
    (r : F.Acts S) (hS : Stationary S) {p : Values M (Hilbert μ)}
    (hp : Realises p z) (hc : mean μ p ∈ derived d N)

include D s t hN ez hn hα hz r hS hp hc
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem Twisted.second_error (P : M →ₗ[ℝ] U) (J : M →ₗ[ℝ] W)
    (γ : U →ₗ[ℝ] U →ₗ[ℝ] W)
    (kill : ∀ x ∈ N, ∀ z ∈ derived d N, J (d.ad x z) = 0)
    (br : ∀ x ∈ N, ∀ y ∈ N, γ (P x) (P y) = J (d.ad x y)) (a : L) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    J (avg β a - avg α a) = J (d.ad (avg α a) (mean μ p)) -
      (1/2:ℝ) • pair γ (push P p) (eta P α a + eta P β a) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _
  obtain ⟨Q⟩ := split_exists D
  have hv := s.between D Q t hz ez a
  obtain ⟨q,hq⟩ := (realise _ (fun l => hv.velocity.linear l 2 (by simp))).exists
  have hq₀ := hS.D_zero (gauge_graph (T := r.spatial) (e := e) (a := a) hp hq hv)
  have av := s.centred_average D hN t hα hz ez hn r hS hp hc a
  let A := (d.ad (avg α a)).toLinearMap
  let X := q + push A p - (β a - α a)
  have hX : Realises (push ((2:ℝ) • J) X)
      (fun ω => γ (rep (push P p) ω) (rep (eta P α a + eta P β a) ω)) := by
    refine (((hq.add (hp.push A)).sub ((rep_real _).sub (rep_real _))).push _).congr ?_
    have ha := ((fluct_real (α a)).push P).add ((fluct_real (β a)).push P)
    filter_upwards [hn,hα a,s.difference D hN t ez hn a,
      (rep_real _).unique (hp.push P),(rep_real _).unique ha] with ω hx hy hd he hf
    dsimp only [eta,LinearMap.comp_apply]
    rw [he,hf,← map_add P]
    have hb : rep (β a) ω - mean μ (β a) ∈ N := by
      convert N.sub_mem (N.add_mem hd hy) (Cocycle.derived_le hN av) using 1
      abel
    rw [br _ hx _ (N.add_mem hy hb)]
    exact compare_second D hN J kill hx hd av
  have he := Realises.bilinear γ hX
  rw [mean_push,LinearMap.smul_apply,show X = q + push A p - (β a - α a) from rfl,map_sub,map_add,hq₀,zero_add,
    mean_push,map_sub J,map_sub (mean μ)] at he
  rw [← he]
  change J (mean μ (β a) - mean μ (α a)) =
    J (d.ad (avg α a) (mean μ p)) -
      (1/2:ℝ) • (2:ℝ) • (J (d.ad (avg α a) (mean μ p)) - J (mean μ (β a) - mean μ (α a)))
  module

end Cocycle

end QINilpotent.PaperI.Scaling
