module

public import QINilpotent.PaperI.InnerFixed.Coboundary

/-! Compare the two centred logarithms modulo the derived algebra of the ideal. -/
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
variable (r : F.Acts S) (strong : S.Strong) (hN : d.ideal N)
    (hx : Gauge e r.spatial x) (s : F.Twisted e x α) (hα : Concentrated N α)
variable (hy : Gauge e r.spatial y) (t : F.Twisted e y β) (hβ : Concentrated N β)
    {k : H} {z : Ω → M} {p : Values M (Hilbert μ)}
    (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (Cocycle.post d k y ω))
    (hn : ∀ᵐ ω ∂μ, z ω ∈ N) (hp : Realises p z)
    (hm : ∀ a, d.Ad k⁻¹ (mean μ (β a)) - mean μ (α a) ∈ derived d N)

include r hN hx s hα hy t hβ D ez hn hm in
theorem Twisted.centred_difference (g : G) (hg : mean μ (β (e.exp.symm g)) ∈ N) :
    ∀ᵐ ω ∂μ,
      (d.Ad k⁻¹ (F.adjust y g ω - mean μ (β (e.exp.symm g))) -
        (F.adjust x g ω - mean μ (α (e.exp.symm g)))) -
        (z (F.shift g ω) - z ω) ∈ derived d N := by
  have ha := Ad_ideal D hN k⁻¹ hg
  have hb : mean μ (α (e.exp.symm g)) ∈ N := by
    simpa only [sub_sub_cancel] using N.sub_mem ha (derived_le hN (hm (e.exp.symm g)))
  have hk : mean μ (conjugate d k β (e.exp.symm g)) ∈ N := by
    rw [conjugate_mean]
    exact ha
  filter_upwards [Twisted.increment D r hN hx (gauge_post D hy k) s (t.post k) hα
    (Concentrated.conjugate D hN hβ k) ez hn g hb hk] with ω hw
  rw [adjust_post] at hw
  rw [map_sub (d.Ad _)]
  convert (derived d N).sub_mem hw (hm (e.exp.symm g)) using 1
  abel

end Cocycle

end QINilpotent.PaperI.Scaling
