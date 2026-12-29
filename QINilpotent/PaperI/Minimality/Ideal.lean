module

public import QINilpotent.PaperI.Minimality.Lift

/-! A row vanishing on the ambient brackets cuts out an ideal. Pointwise constancy suffices for attainment. -/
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
variable {u : Hilbert μ} (l : Dual ℝ M) (hu : PolyMoments μ u)
    (hd : ∀ a, S.HasD e a u (fluct (α a) l)) (hm : ∀ a, PolyMoments μ (rep (α a)))
variable (hN : d.ideal N) (kill : ∀ a : M, ∀ b ∈ N, l (d.ad a b) = 0)
    {n : M} (hn : n ∈ N) (hl : l n = -1)

include kill in
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] [TopologicalSpace G] in
theorem kills_derived (a : M) (ha : a ∈ derived d N) : l a = 0 := by
  have hh : derived d N ≤ LinearMap.ker l := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,_,y,hy,rfl⟩
    exact kill x _ hy
  exact hh ha

include hN kill in
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] [TopologicalSpace G] in
theorem kernel_ideal : d.ideal (N ⊓ LinearMap.ker l) :=
  fun a _ hb => ⟨hN a hb.1,kill a _ hb.1⟩

omit [IsTopologicalGroup H] [TopologicalSpace G] in
theorem concentrated_of_const (c : L → M) (h : ∀ a, ∀ᵐ ω ∂μ, rep (β a) ω - c a ∈ N) :
    Concentrated N β := by
  intro a
  have hh := mean_mem ((rep_real (β a)).sub (ones_real (c a))) (h a)
  rw [map_sub,mean_const] at hh
  filter_upwards [h a] with ω hw
  simpa only [sub_sub_sub_cancel_right] using N.sub_mem hw hh

end Cocycle

end QINilpotent.PaperI.Scaling
