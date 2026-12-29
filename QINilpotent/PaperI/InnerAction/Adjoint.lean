module

public import QINilpotent.PaperI.InnerAction.Logarithm

/-! The adjoint action descends through a fixed system of coordinates on the inner first quotient. -/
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

structure Outer (e : ExpChart G L) (l : ExpChart K H) (A : L →ₗ[ℝ] H) (N : Submodule ℝ H)
    (U : Type*) [AddCommGroup U] [Module ℝ U] where
  ideal : l.ideal N
  curv : ∀ a b, A (e.ad a b) - l.ad (A a) (A b) ∈ N
  p : H →ₗ[ℝ] U
  s : U →ₗ[ℝ] H
  mem : ∀ v, s v ∈ N
  inv : ∀ v, p (s v) = v
  kill : ∀ x ∈ N, ∀ y ∈ N, p (l.ad x y) = 0
  stable : ∀ x y, y ∈ N → p y = 0 → p (l.ad x y) = 0

namespace Outer
variable (P : Outer e l A N U)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ H] in
theorem ad_congr {x y u v : H} (hx : x-y ∈ N) (hu : u ∈ N) (hv : v ∈ N)
    (he : P.p u = P.p v) : P.p (l.ad x u) = P.p (l.ad y v) := by
  have hh := P.kill _ hx _ hu
  rw [map_sub,sub_apply,map_sub,sub_eq_zero] at hh
  have eq := P.stable y _ (N.sub_mem hu hv) (by rw [map_sub,he,sub_self])
  rw [map_sub,map_sub,sub_eq_zero] at eq
  exact hh.trans eq

include D in
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ H] in
theorem adj_congr {x y u v : H} (hx : x-y ∈ N) (hu : u ∈ N) (hv : v ∈ N)
    (he : P.p u = P.p v) : P.p (l.Ad (l.exp x) u) = P.p (l.Ad (l.exp y) v) := by
  have hh (i : ℕ) : (l.ad x ^ i) u ∈ N ∧ (l.ad y ^ i) v ∈ N ∧
      P.p ((l.ad x ^ i) u) = P.p ((l.ad y ^ i) v) := by
    induction i with
    | zero => exact ⟨hu,hv,he⟩
    | succ i ih =>
      rw [pow_succ',pow_succ']
      exact ⟨P.ideal _ ih.1,P.ideal _ ih.2.1,P.ad_congr hx ih.1 ih.2.1 ih.2.2⟩
  have eq (a b : H) := D.Ad_series a b 1
  simp only [one_smul] at eq
  simp only [eq,map_sum,map_smul,fun i => (hh i).2.2]

end Outer

end QINilpotent.PaperI.Mark
