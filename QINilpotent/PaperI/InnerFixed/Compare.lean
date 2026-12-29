module

public import QINilpotent.PaperI.InnerFixed.Difference

/-! Two scalar integrals of corresponding rows differ by one fixed coboundary. -/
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
variable (l q : Dual ℝ M) (kill : ∀ z ∈ derived d N, l z = 0)
    (kill' : ∀ z ∈ derived d N, q z = 0) (rel : ∀ z ∈ N, q z = l (d.Ad k⁻¹ z))

include r strong hN hx s hα hy t hβ D ez hn hm hp kill kill' rel

theorem Twisted.row_change (g : G) (hg : mean μ (β (e.exp.symm g)) ∈ N) :
    Scalar.integral e S ((fluct.comp β).flip q) g =
      Scalar.integral e S ((fluct.comp α).flip l) g + (S.T g (p l) - p l) := by
  have ha := Ad_ideal D hN k⁻¹ hg
  have hb : mean μ (α (e.exp.symm g)) ∈ N := by
    simpa only [sub_sub_cancel] using N.sub_mem ha (derived_le hN (hm (e.exp.symm g)))
  let u := Scalar.integral e S ((fluct.comp α).flip l) g
  apply Lp.ext
  filter_upwards [t.inner_ae D r strong hN hy hβ q kill' g hg,
    s.inner_ae D r strong hN hx hα l kill g hb,t.adjust_mem D r hN hy hβ g hg,
    s.centred_difference D r hN hx hα hy t hβ ez hn hm g hg,
    Lp.coeFn_add u (S.T g (p l) - p l),Lp.coeFn_sub (S.T g (p l)) (p l),
    r g (p l),hp l,(F.mp g).quasiMeasurePreserving.ae_eq_comp (hp l)]
    with ω b a ht hw add sub shift h₁ h₂
  have hh := kill _ hw
  rw [map_sub l,map_sub l,map_sub l (z _),sub_eq_zero,sub_eq_iff_eq_add',← rel _ (N.sub_mem ht hg)] at hh
  rw [b,add,Pi.add_apply,sub,Pi.sub_apply,shift,h₂,h₁]
  rw [← a] at hh
  exact hh

end Cocycle

end QINilpotent.PaperI.Scaling
