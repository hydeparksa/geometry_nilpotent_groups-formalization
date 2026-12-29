module

public import QINilpotent.PaperII.SymbolTestWeight.Projection

/-! A correction supported in one Carnot degree. On that degree subtracting
its boundary term leaves just the projected cycle. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

omit [FiniteDimensional ℝ V]

theorem kernel_stable (H : Stratified e D i c) (n : ℕ) :
    StableChain H (boundaryMap H n).ker := by
  intro a A m C h
  apply (cycle_iff H).mp
  intro b
  rw [Homology.push_apply,← ce_pull H (Homology.bracket m)]
  exact (cycle_iff H).mpr h _

noncomputable def cut (H : Stratified e D i c) (n j : ℕ) : End ℝ (Chain L n) where
  toFun C := C.comp (project H n j).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_on (H : Stratified e D i c) (b : chainWeight e D j C) :
    cut H n j C = C := ContinuousLinearMap.ext (project_eval H b)

theorem cut_off (H : Stratified e D i c) (b : chainWeight e D j C) (h : j ≠ k) :
    cut H n k C = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  change C (project H n k a) = 0
  exact by_contra (fun e => h (compare_degree b (project_weight H k a) e))

abbrev Gauge (H : Stratified e D i c) (n : ℕ) :=
  Projection H (boundaryMap H n).ker

namespace Gauge

variable (P : Gauge H n)
include P

theorem cycle (C : Chain L (n+1)) : Cycle e (P.P C) := (cycle_iff H).mpr (P.mem C)

theorem identity {C : Chain L (n+1)} (a : Cycle e C) : P.P C = C :=
  P.fixes ((cycle_iff H).mp a)

theorem correction (j : ℕ) :
    ∃ J : Chain L n →ₗ[ℝ] Chain L (n+1),
      (∀ B : Chain L (n+1), chainWeight e D j B → J (boundaryMap H n B) = B - P.P B) ∧
      ∀ k, k ≠ j → ∀ C, chainWeight e D k C → J C = 0 := by
  let f : End ℝ (Chain L (n+1)) := LinearMap.id + (-1:ℝ) • P.P
  have k : (boundaryMap H n).ker ≤ f.ker := by
    intro C hc
    change C + (-1:ℝ) • P.P C = 0
    rw [P.fixes hc]
    exact ContinuousLinearMap.ext fun a => (show C a + (-1:ℝ) • C a = 0 by simp)
  obtain ⟨A,hA⟩ := factor_add k
  refine ⟨A.comp (cut H n j),?_,?_⟩
  · intro B b
    rw [LinearMap.comp_apply,cut_on H (boundary_weight H b)]
    rw [hA]
    apply ContinuousLinearMap.ext
    intro a
    change B a + (-1:ℝ) • (P.P B a) = B a - P.P B a
    simp [sub_eq_add_neg]
  · intro k e C w
    rw [LinearMap.comp_apply,cut_off H w e,map_zero]

end Gauge

end SymbolTest

end QINilpotent.PaperII
