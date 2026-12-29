module

public import QINilpotent.PaperI.ChangeMarking.Law

/-! Absorb the mean of the relative gauge into the constant factor. -/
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

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] [TopologicalSpace G]
    [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem relative_post (x y : Ω → M) (g h : H) (ω : Ω) :
    post d h (fun u => d.relative (x u) (post d g y u)) ω =
      d.relative (x ω) (post d (g*h) y ω) := by
  apply d.exp.injective
  simp only [post_exp,d.exp_relative,mul_assoc]

include D r hS hN hx hy s t hα hβ

theorem Twisted.normalise :
    ∃ (g : H) (z : Ω → M) (p : Values M (Hilbert μ)),
      Gauge e r.spatial z ∧ (z =ᵐ[μ] fun ω => d.relative (x ω) (Cocycle.post d g y ω)) ∧
      (∀ᵐ ω ∂μ, z ω ∈ N) ∧ Realises p z ∧ mean μ p ∈ derived d N := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨c,hc⟩ := s.constant_exists D r hS hN hx hy t hα hβ
  let g := d.exp (-c)
  have hk := hx.relative Q (gauge_post D hy g)
  obtain ⟨h,p,hp,hn,hm⟩ := centre_log D hN hk (adjust_relative D hN hc)
  exact ⟨g*h,_,p,gauge_post D hk h,Eventually.of_forall (relative_post x y g h),hn,hp,hm⟩

theorem Twisted.compare :
    ∃ g : H, ∀ a, d.Ad g (mean μ (β a)) - mean μ (α a) ∈ derived d N := by
  obtain ⟨g,z,p,hz,ez,hn,hp,hm⟩ := s.normalise D r hS hN hx hy t hα hβ
  refine ⟨g⁻¹,fun a => ?_⟩
  have he := s.centred_average D hN (t.post g) hα hz.poly.all ez hn r hS hp hm a
  rwa [conjugate_mean] at he

theorem Twisted.inner_eq : N.comap ((mean μ).comp α) = N.comap ((mean μ).comp β) := by
  obtain ⟨g,hg⟩ := s.compare D r hS hN hx hy t hα hβ
  ext a
  change mean μ (α a) ∈ N ↔ mean μ (β a) ∈ N
  rw [← Ad_ideal_iff D hN g (mean μ (β a))]
  have hk := derived_le hN (hg a)
  exact ⟨fun h => by simpa only [sub_add_cancel] using N.add_mem hk h,
    fun h => by simpa only [sub_sub_cancel] using N.sub_mem h hk⟩

end Cocycle

end QINilpotent.PaperI.Scaling
