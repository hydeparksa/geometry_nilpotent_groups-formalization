module

public import QINilpotent.PaperI.RelativeSecond.Second

/-! The relative first primitive changes by the centred logarithm, with its twisted derivative. -/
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

theorem Twisted.first_error {U : Type*} [AddCommGroup U] [Module ℝ U]
    (P : M →ₗ[ℝ] U) (kill : ∀ x ∈ derived d N, P x = 0)
    (ρ : L → Module.End ℝ U) (act : ∀ a x, x ∈ N → ρ a (P x) = P (d.ad (mean μ (α a)) x))
    (a : L) (f : Dual ℝ U) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    S.HasD e a (push P p f)
      ((eta P β a - eta P α a - push (ρ a) (push P p)) f) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _
  obtain ⟨Q⟩ := split_exists D
  have hv := s.between D Q t hz ez a
  obtain ⟨q,hq⟩ := (realise _ (fun l => hv.velocity.linear l 2 (by simp))).exists
  have av := kill _ (s.centred_average D hN t hα hz ez hn r hS hp hc a)
  have he : eta P β a - eta P α a - push (ρ a) (push P p) = push P q := by
    have lhs := (((fluct_real (β a)).push P).sub ((fluct_real (α a)).push P)).sub
      ((hp.push P).push (ρ a))
    apply LinearMap.ext
    intro l
    apply Lp.ext
    refine (lhs l).trans (EventuallyEq.trans ?_ ((hq.push P) l).symm)
    filter_upwards [s.intrinsic D hN t hα hz ez hn hv,hn] with ω hm hw
    apply congrArg l
    have h := kill _ hm
    rw [map_sub,map_sub,map_add] at h
    rw [map_sub] at av
    rw [act _ _ hw,map_sub,map_sub]
    rw [sub_eq_zero] at av h
    rw [av]
    rw [sub_sub_sub_cancel_right]
    exact sub_eq_iff_eq_add.mpr h
  rw [he]
  exact gauge_graph (T := r.spatial) hp hq hv (f.comp P)

end Cocycle

end QINilpotent.PaperI.Scaling
