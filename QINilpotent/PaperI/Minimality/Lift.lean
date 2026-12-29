module

public import QINilpotent.PaperI.InnerFixed.Least

/-! Lift a scalar stationary primitive to a gauge along a fixed vector. -/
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

include hu hd hm in
omit [IsTopologicalGroup H] in
theorem lift_rate (T : Spatial S) (strong : S.Strong) (n : M) (a : L) :
    Rate μ (fun t ω => u (T.shift (e.exp (t • a)) ω) • n) (fun ω => u ω • n)
      (fun ω => l (rep (α a) ω - mean μ (α a)) • n) := by
  have hh := (PolyMoments.rows _).mp (hm a).fluctuation l
  have he : ⇑(fluct (α a) l) =ᵐ[μ] fun ω => l (rep (α a) ω - mean μ (α a)) :=
    ((rep_real (α a)).sub (ones_real (mean μ (α a)))) l
  have hr := T.scalar_rate strong (hd a) hu.all hh.all (ae_eq_refl _) he
  exact hr.linear (LinearMap.toSpanSingleton ℝ M n)

include hu hd hm in
omit [IsTopologicalGroup H] in
theorem lift_gauge (T : Spatial S) (strong : S.Strong) (n : M) :
    Gauge e T (fun ω => u ω • n) := by
  refine ⟨hu.smul (.const n),fun a => ⟨_,?_,lift_rate l hu hd hm T strong n a⟩⟩
  exact (((hm a).sub (.const _)).linear l).smul (.const n)

end Cocycle

end QINilpotent.PaperI.Scaling
