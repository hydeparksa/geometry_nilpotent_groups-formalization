module

public import QINilpotent.PaperII.ShortRoot.Representation

/-! Orthogonal resolution in the skew centraliser. Pairing the skew part of a mixed bracket against a neutral matrix gives its exterior action. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


variable {J : Type*} [Fintype J] {m : J → V →L[ℝ] V}

structure Axes (M : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V))
    (m : J → V →L[ℝ] V) : Prop where
  mem : ∀ i, m i ∈ skewCentraliser M T
  proj : ∀ A ∈ skewCentraliser M T, ∑ i, frob (m i) A • m i = A

theorem axes (M : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :
    ∃ m : Fin (finrank ℝ (skewCentraliser M T)) → V →L[ℝ] V, Axes M T m := by
  let L := skewCentraliser M T
  obtain ⟨f,h⟩ := RankOne.coordinates (frobCore L)
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ L)) ℝ
  let g := L.subtype.comp f.toLinearMap
  have p (u v) : frob (g u) (g v) = ⟪u,v⟫ := h _ _
  refine ⟨g ∘ b,fun i => (f (b i)).property,?_⟩
  intro A hA
  obtain ⟨u,hu⟩ := f.surjective (⟨A,hA⟩ : L)
  rw [← show g u = A from congrArg Subtype.val hu]
  simp only [Function.comp_apply,p,← map_smul,← map_sum]
  exact congrArg g (b.sum_repr' u)

namespace Parameters
variable (d : Parameters M D α U)

include d in
theorem orthogonal (h : A ∈ skewCentraliser M T) (B : T) : frob A B.val = 0 := by
  have p := frob_adj A B.val
  rw [(d.closed.skew_iff.mp h.2).2,d.torus.sym B.property,map_neg,LinearMap.neg_apply] at p
  linarith

theorem pair (h : A ∈ skewCentraliser M T) (β : T →ₗ[ℝ] ℝ) (u v : U) :
    frob A (rotation β (d.lower u) (d.lower v)) = -⟪v,d.ad A u⟫ := by
  rw [Strings.rotation,map_sub,map_smul,d.orthogonal h,smul_zero,sub_zero,frob_symm,frob_br,
    ContinuousLinearMap.adjoint_adjoint,br_skew,map_neg,← d.inner,d.lower_ad h.1]

theorem resolve (a : Axes M T m) {β : T →ₗ[ℝ] ℝ} (p : β ≠ 0)
    (hu : d.lower u ∈ rootSpace M T (-β)) (hv : d.lower v ∈ rootSpace M T (-β)) :
    rotation β (d.lower u) (d.lower v) = - ∑ l, ⟪v,d.ad (m l) u⟫ • m l := by
  have t := a.proj _ (Strings.neutral d.toChamber p hu hv)
  simp_rw [d.pair (a.mem _),neg_smul,Finset.sum_neg_distrib] at t
  exact t.symm

end Parameters

end QINilpotent.PaperII.Short
