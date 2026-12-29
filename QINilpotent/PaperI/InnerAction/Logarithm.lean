module

public import QINilpotent.PaperI.InnerIdeal.Invariants
public import QINilpotent.Common.FiniteSeries

/-! The mean respects logarithmic multiplication modulo any ideal containing its curvature. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

variable {G L K H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : ExpChart K H}
    {N : Submodule ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {c d : ℕ} (C : CentralFiltration e c) (D : CentralFiltration l d)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ H]

namespace Outer

def prolong {k : ℕ} (le : c ≤ k) : CentralFiltration e k where
  smooth := C.smooth
  stage := C.stage
  start := C.start
  stop := eq_bot_iff.mpr (C.stop ▸ C.nested le)
  nested := C.nested
  lower := C.lower

def relation (A : L →ₗ[ℝ] H) (N : Submodule ℝ H) :=
  N.comap (LinearMap.snd ℝ L H - A.comp (LinearMap.fst ℝ L H))

variable (hi : l.ideal N) (curv : ∀ a b, A (e.ad a b) - l.ad (A a) (A b) ∈ N)

include D hi curv in
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ H] in
theorem compatible {a b : L} {u v : H} (ha : u - A a ∈ N)
    (hb : v - A b ∈ N) : l.ad u v - A (e.ad a b) ∈ N := by
  have hh := N.sub_mem (N.sub_mem (hi u hb) (hi (A b) ha)) (curv a b)
  rw [map_sub,map_sub,ExpChart.ad_skew D.smooth (A b) u,
    ExpChart.ad_skew D.smooth (A b) (A a)] at hh
  convert hh using 1
  abel

include C D hi curv in
theorem log_mul (x y : L) : l.product (A x,A y) - A (e.product (x,y)) ∈ N := by
  let C' := prolong C (le_max_left c d)
  let D' := prolong D (le_max_right c d)
  have st : (C'.pairChart D').closedUnder (relation A N) := by
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb
    rw [C'.pair_ad]
    exact compatible D hi curv ha hb
  have he (z : L) : (z,A z) ∈ relation A N := by
    change A z - A z ∈ N
    rw [sub_self]
    exact N.zero_mem
  exact (C'.pair D').product_mem st (he x) (he y)

end Outer

end QINilpotent.PaperI.Mark
