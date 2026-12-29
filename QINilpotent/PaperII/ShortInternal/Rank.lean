module

public import QINilpotent.PaperII.ShortInternal.Simple
public import QINilpotent.PaperII.FaceOrbit.Cover

/-! A distinct principal orbit always loses horizontal rank. The deletion hypothesis raises the loss to two, even at a point outside the lowering chart. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X W : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {Y : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {P Q : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

noncomputable def compression (E : Submodule ℝ V) (a : V ≃ₗ[ℝ] V) : E →ₗ[ℝ] E :=
  E.orthogonalProjectionOnto.toLinearMap.comp (a.toLinearMap.comp E.subtype)

theorem compression_range (E : Submodule ℝ V) (a : V ≃ₗ[ℝ] V) :
    (compression E a).range = (push (operator a) E).map E.orthogonalProjectionOnto.toLinearMap := by
  rw [compression,LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype]
  rfl

theorem drop (p : Generated M Y μ) (j : J ⊆ nodes M Y)
    (m : a ∈ M) (h : push (operator a) (piece μ J) ∉ orbit M (piece μ J)) :
    0 < finrank ℝ (compression (piece μ J) a).ker ∧
    (FaceOrbit.Wide M Y μ J → 2 ≤ finrank ℝ (compression (piece μ J) a).ker) := by
  let E := piece μ J
  obtain ⟨B,b,C,k,t⟩ := p.torus.factors p.closed p.polar p.regular
    (mem_operators.mpr m)
  let F := push C E
  have w : F ∈ tops M Y E := ⟨_,k,rfl⟩
  have u : push (operator a) E = push B F := by rw [t,push_mul]
  have z : E ≠ F := fun l => h ⟨B,b,by rw [u,← l]⟩
  have f : finrank ℝ F = finrank ℝ E := push_finrank k E
  have r : finrank ℝ ↥(E ⊓ F) < finrank ℝ E := by
    by_contra! d
    have q := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := E) (b := F)) d
    have v := Submodule.eq_of_le_of_finrank_le (inf_le_right (a := E) (b := F)) (f.le.trans d)
    exact z (q.symm.trans v)
  have rank := (compression E a).finrank_range_add_finrank_ker
  rw [compression_range,u] at rank
  have e : finrank ℝ ((push B F).map E.orthogonalProjectionOnto.toLinearMap) ≤
      finrank ℝ ↥(E ⊓ F) := by
    obtain ⟨I,i,v⟩ := FaceOrbit.describe p j w
    rw [v,inf_comm]
    exact FaceOrbit.bound p i j b
  change 0 < finrank ℝ (compression E a).ker ∧ _
  refine ⟨by omega,fun q => ?_⟩
  have v : finrank ℝ ↥(E ⊓ F) + 2 ≤ finrank ℝ E := FaceOrbit.at_base p j q w z
  change 2 ≤ finrank ℝ (compression E a).ker
  omega

end QINilpotent.PaperII.Short
