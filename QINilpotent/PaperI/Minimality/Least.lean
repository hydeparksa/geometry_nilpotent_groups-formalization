module

public import QINilpotent.PaperI.Minimality.Remove

/-! On the least attained ideal every primitive row annihilating the action vanishes. -/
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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (hx : Gauge e h.acts.spatial x) (s : F.Twisted e x α) (hα : Concentrated N α)
    (least : F.Least e S N)
    (l : Dual ℝ M) (kill : ∀ a : M, ∀ b ∈ N, l (d.ad a b) = 0)
    {u : Hilbert μ} (hu : PolyMoments μ u) (hd : ∀ a, S.HasD e a u (fluct (α a) l))

include D C h mom hx s hα least kill hu hd

theorem Marked.no_primitive : ∀ b ∈ N, l b = 0 := by
  intro b hb
  by_contra he
  let n := (-(l b)⁻¹) • b
  have hn : n ∈ N := N.smul_mem _ hb
  have hl : l n = -1 := by unfold n; rw [map_smul,smul_eq_mul,neg_mul,inv_mul_cancel₀ he]
  have hm := h.after_moments D C mom hx s
  obtain ⟨Q⟩ := split_exists D
  have hy := hx.product Q (lift_gauge l hu hd hm h.acts.spatial h.strong n)
  obtain ⟨β,t⟩ := (h.twist D C Q hy).exists
  have hc := s.remove_row D l hu hd hm least.ideal kill hn hl h.acts h.strong hα t
  have ha : F.Attained e S (N ⊓ LinearMap.ker l) := ⟨h.acts,_,β,hy,t,hc⟩
  exact he ((least.le (kernel_ideal l least.ideal kill) ha hb).2)

end Cocycle

end QINilpotent.PaperI.Scaling
