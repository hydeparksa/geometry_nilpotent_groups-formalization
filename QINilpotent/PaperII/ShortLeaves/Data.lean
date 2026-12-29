module

public import QINilpotent.PaperII.ShortProjection.Degree
public import QINilpotent.PaperII.ShortProjection.Rotate
public import QINilpotent.PaperII.ShortRank.Regular
public import QINilpotent.PaperII.ShortSigned.Endleaf

/-! The projected leaf used in both the commuting-plane and the proper-face arguments. Its regular part may be smaller than the source. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'}

def Rank (J : Subgroup (V ≃ₗ[ℝ] V)) (U : Submodule ℝ V) (e : ExpChart G L) (i : U →ₗ[ℝ] L) :=
  ∀ a : V ≃ₗ[ℝ] V, a ∈ J →
    ThinKernel e i (U.orthogonalProjectionOnto.toLinearMap.comp (a.toLinearMap.comp U.subtype)) →
    push (operator a) U ∈ orbit J U

def Single (J : Subgroup (V ≃ₗ[ℝ] V)) (U : Submodule ℝ V) :=
  ∀ a : V ≃ₗ[ℝ] V, a ∈ J → push (operator a) U ∈ orbit J U

omit [FiniteDimensional ℝ L] [MeasurableSpace G] in
theorem Single.rank {U : Submodule ℝ V} {i : U →ₗ[ℝ] L} (h : Single J U) :
    Rank J U e i := fun a m _ => h a m

structure Projected (d : Loss.System J T W) {i : d.row 0 →ₗ[ℝ] L} (H : Stratified e D i c)
    (Q : Stratified e' D' j c') (μ : Measure G) where
  f : G → N
  π : N →* G
  incl : G →* N
  s : Set G
  u : G → d.Parameters
  projection : Graded e i e' j π (proj d 0)
  inclusion : Graded e' j e i incl (d.row 0).subtype
  lipschitz : ∃ k, LipschitzWith k f
  embedding : IsEmbedding f
  growth : ProperGrowth (π ∘ f)
  bounded : PairBound Q (fun x => (incl (π (f x)))⁻¹ * f x)
  sheet : Sheet H μ (π ∘ f) s
  full : Single J (d.row 0) → ∀ᵐ x ∂μ, x ∈ s
  graph : ∀ᵐ x ∂μ, x ∈ s → ∀ v, diff e i (Q.horizontal.p ∘ f) x v =
    d.graph (u x) (H.pansuBlock (π ∘ f) x v).val
  moved : ¬∃ n : N, ∀ x, f x = n * incl (π (f x))

namespace Projected

variable (P : Projected d H Q μ)

abbrev F : G → G := P.π ∘ P.f

def w (x : G) := e'.exp.symm ((P.incl (P.F x))⁻¹ * P.f x)

noncomputable def g (x : G) := Q.horizontal.p ((P.incl (P.F x))⁻¹ * P.f x)

theorem first (x : G) : Q.first (P.w x) = P.g x := by
  rw [← Q.horizontal_exp,w,g,e'.exp.apply_symm_apply]

theorem g_eq (x : G) : P.g x = Q.horizontal.p (P.f x) - (H.horizontal.p (P.F x)).val := by
  rw [g,Q.horizontal.add,Q.horizontal.inv,P.inclusion.horizontal Q H,neg_add_eq_sub]
  rfl

theorem top (x : G) : proj d 0 (P.g x) = 0 := by
  have eq : H.horizontal.p (P.F x) = proj d 0 (Q.horizontal.p (P.f x)) :=
    P.projection.horizontal H Q _
  rw [g_eq,map_sub,RowCriterion.top,← eq,sub_self]

theorem bounds : ∃ C : ℝ, ∀ x, ‖P.g x‖ ≤ C ∧ ‖Q.layer 1 (P.w x)‖ ≤ C := by
  obtain ⟨S,hs,b⟩ := P.bounded
  have cp : Continuous (pair Q) := Q.horizontal.cont.prodMk
    ((Q.layer 1).continuous_of_finiteDimensional.comp e'.exp.symm.continuous)
  obtain ⟨C,c⟩ := hs.exists_bound_of_continuousOn cp.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,m,t⟩ := b x
  have q := c y m
  rw [← t,Prod.norm_def,max_le_iff] at q
  exact q

end Projected

end QINilpotent.PaperII.Short
