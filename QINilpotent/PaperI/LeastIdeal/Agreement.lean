module

public import QINilpotent.PaperI.RelativeGauge.Compare

/-! Two gauges agreeing modulo an ideal have the same adjusted velocity modulo that ideal. -/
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

include D

theorem Twisted.agreement (hN : d.ideal N)
    (s : F.Twisted e x α) (t : F.Twisted e y β)
    (h : ∀ᵐ ω ∂μ, x ω - y ω ∈ N) (a : L) :
    ∀ᵐ ω ∂μ, rep (α a) ω - rep (β a) ω ∈ N := by
  have : IsClosed (N : Set M) := N.isClosed_of_finiteDimensional
  have hs := (s a).linear N.mkQ
  have ht := (t a).linear N.mkQ
  have eq (r : ℝ) : (fun ω => N.mkQ (F.adjust x (e.exp (r • a)) ω)) =ᵐ[μ]
      fun ω => N.mkQ (F.adjust y (e.exp (r • a)) ω) := by
    filter_upwards [h,(F.mp (e.exp (r • a))).quasiMeasurePreserving.ae h] with ω hw hw'
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    exact change_mod D hN hw (by simp) hw'
  have he := (hs.congr eq (ae_eq_refl _) (ae_eq_refl _)).unique ht
  filter_upwards [he] with ω hw
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ _ = 0
  rw [map_sub,hw,sub_self]

theorem Twisted.inherit (hN : d.ideal N) (s : F.Twisted e x α) (t : F.Twisted e y β)
    (hα : Concentrated N α) (h : ∀ᵐ ω ∂μ, y ω - x ω ∈ N) : Concentrated N β :=
  hα.transfer (t.agreement D hN s h)

end Cocycle

end QINilpotent.PaperI.Scaling
