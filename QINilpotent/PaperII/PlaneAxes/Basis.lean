module

public import QINilpotent.PaperII.PlaneTest.Tests

/-! The kernel lines of the available tests supply a basis for a plane of one dimension more. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}

def axes (J : Subgroup (V ≃ₗ[ℝ] V)) (B R : Submodule ℝ V) : Set V :=
  {z | z ∈ R ∧ ∃ A ∈ MatrixGroup.principal J,
    ∀ y ∈ R, B.orthogonalProjectionOnto (A y) = 0 → y ∈ ℝ ∙ z}

theorem axis_basis (m : Submodule.span ℝ (axes J B R) = R) (n : finrank ℝ R = d + 1) :
    ∃ b : Basis (Fin (d+1)) ℝ R, ∀ j, (b j : V) ∈ axes J B R := by
  obtain ⟨b,t⟩ := Neutral.basis_in m
  let e := finCongr n
  exact ⟨b.reindex e,fun j => by rw [b.reindex_apply]; exact t _⟩

theorem factor_drop {b : Basis (Fin (d+1)) ℝ R} {j : Fin (d+1)}
    (m : (b j : V) ∈ axes J B R) :
    ∃ A ∈ MatrixGroup.principal J, ∃ D : B →L[ℝ] R,
      ∀ y : R, D (B.orthogonalProjectionOnto (A y.val)) = GraphLabel.drop b j y := by
  obtain ⟨_,A,a,t⟩ := m
  let L := (B.orthogonalProjectionOnto.comp (A.comp R.subtypeL)).toLinearMap
  obtain ⟨s,r⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨q,e⟩ := s.exists_extend
  refine ⟨A,a,(GraphLabel.drop b j).comp q.toContinuousLinearMap,fun y => ?_⟩
  have z : L (q (L y) - y) = 0 := by
    have v : q (L y) = s (L.rangeRestrict y) := LinearMap.congr_fun e (L.rangeRestrict y)
    rw [map_sub,v,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun r (L.rangeRestrict y))
  obtain ⟨c,u⟩ := Submodule.mem_span_singleton.mp (t _ (q (L y) - y).property z)
  have f : q (L y) - y = c • b j := Subtype.ext u.symm
  change GraphLabel.drop b j (q (L y)) = _
  rw [← sub_eq_zero,← map_sub,f,map_smul,GraphLabel.drop_self,smul_zero]

end QINilpotent.PaperII.PlaneTest
