module

public import QINilpotent.PaperI.MotionLog.Equation

/-! The actual logarithm modulo the third intrinsic term defines a motion on the inner subgroup. -/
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
variable {F : Cocycle μ G d} {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}

noncomputable def motion (D : CentralFiltration d m) (r : F.Acts S) (h : LayerPair d N p q B)
    {J : Subgroup G} (inN : ∀ g ∈ J, ∀ᵐ ω ∂μ, F.b g ω ∈ N)
    (a : G → U) (mark : ∀ ⦃g⦄, g ∈ J → ∀ ⦃k⦄, k ∈ J → a (g*k) = a g + a k) :
    Motion r.spatial J B where
  a := a
  f g ω := p (F.b g ω) - a g
  k g ω := corrected p q B (a g) (F.b g ω)
  skew := h.skew
  mark := mark
  first g hg k hk := by
    filter_upwards [F.rule g k,inN _ hg,(F.mp g).quasiMeasurePreserving.ae (inN _ hk)]
      with ω he ha hb
    rw [he,h.first D ha hb,mark hg hk]
    change _ = _ + (p (F.b k (F.shift g ω)) - _)
    abel
  second g hg k hk := by
    filter_upwards [F.rule g k,inN _ hg,(F.mp g).quasiMeasurePreserving.ae (inN _ hk)]
      with ω he ha hb
    rw [he,mark hg hk]
    exact h.equation D ha hb _ _
  first_all g l := by
    simp only [map_sub]
    exact ((F.moments g).linear (l.comp p)).sub (.const _)
  second_all g := by
    exact ((F.moments g).linear q).sub ((HasMoments.const (1/2 : ℝ)).smul
      ((F.moments g).linear ((B (a g)).comp p)))
  first_one := by
    have ha : a 1 = 0 := by simpa only [one_mul,left_eq_add] using mark J.one_mem J.one_mem
    filter_upwards [F.one] with ω he
    rw [he,ha,map_zero,sub_zero]
  second_one := by
    filter_upwards [F.one] with ω he
    simp [corrected,he]

end Cocycle

end QINilpotent.PaperI.Scaling
