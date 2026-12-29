module

public import QINilpotent.PaperI.EstimateWeight.Basic
public import QINilpotent.Common.LieChart
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The integral dilation action gives a positive Lie algebra grading,
independently of the grading used to generate the group. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

namespace GradedScale
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (A : GradedScale e)

noncomputable def hom (r : ℝ) : G →* G where
  toFun g := e.exp (A.act r (e.exp.symm g))
  map_one' := by rw [← e.zero,e.exp.symm_apply_apply,map_zero]
  map_mul' x y := by
    have eq := A.product r (e.exp.symm x) (e.exp.symm y)
    simp only [ExpChart.product,e.exp.apply_symm_apply] at eq
    rw [eq,e.exp.apply_symm_apply]

theorem hom_continuous (r : ℝ) : Continuous (A.hom r) :=
  e.exp.continuous.comp ((A.act r).continuous.comp e.exp.symm.continuous)

theorem hom_exp (r : ℝ) (x : L) : A.hom r (e.exp x) = e.exp (A.act r x) := by
  change e.exp (A.act r (e.exp.symm (e.exp x))) = _
  rw [e.exp.symm_apply_apply]

theorem hom_log (r : ℝ) : e.logHom e (A.hom r) (A.hom_continuous r) = A.act r := by
  ext x
  rw [ExpChart.logHom_apply,A.hom_exp,e.exp.symm_apply_apply]

theorem bracket [IsTopologicalGroup G] (law : smoothLaw e) (r : ℝ) (x y : L) :
    A.act r (e.ad x y) = e.ad (A.act r x) (A.act r y) := by
  rw [← A.hom_log]
  exact ExpChart.logHom_ad law law _ _ x y

noncomputable def layer (n : ℕ) := End.eigenspace (A.act 2).toLinearMap ((2:ℝ)^n)

theorem mem_layer {x : L} {n : ℕ} : x ∈ A.layer n ↔ A.act 2 x = (2:ℝ)^n • x :=
  End.mem_eigenspace_iff

theorem independent : iSupIndep A.layer :=
  (End.eigenspaces_iSupIndep (A.act 2).toLinearMap).comp
    (pow_right_strictMono₀ (one_lt_two : (1:ℝ) < 2)).injective

theorem full : ⨆ n, A.layer n = ⊤ := by
  apply top_unique
  rw [← A.basis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact le_iSup A.layer (A.weight j) ((A.mem_layer).mpr (A.eigen 2 j))

theorem coord (x : L) (r : ℝ) (j : Fin (finrank ℝ L)) :
    A.basis.coord j (A.act r x) = r^A.weight j * A.basis.coord j x := by
  have eq : (A.basis.coord j).comp (A.act r).toLinearMap =
      r^A.weight j • A.basis.coord j := by
    apply A.basis.ext
    intro k
    change A.basis.coord j (A.act r (A.basis k)) = r^A.weight j • A.basis.coord j (A.basis k)
    rw [A.eigen,map_smul]
    by_cases h : k = j <;> simp [h,Basis.coord_apply]
  exact LinearMap.congr_fun eq x

theorem absent {n : ℕ} (h : n ∉ range A.weight) : A.layer n = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply A.basis.ext_elem
  intro j
  have k := A.coord x 2 j
  rw [A.mem_layer.mp hx,map_smul,smul_eq_mul] at k
  have hne : (2:ℝ)^n ≠ (2:ℝ)^A.weight j :=
    fun eq => h ⟨j,(pow_right_strictMono₀ one_lt_two).injective eq.symm⟩
  simp only [map_zero,zero_apply]
  exact (mul_eq_mul_right_iff.mp k).resolve_left hne

theorem graded [IsTopologicalGroup G] (law : smoothLaw e)
    {x y : L} {n m : ℕ} (hx : x ∈ A.layer n) (hy : y ∈ A.layer m) :
    e.ad x y ∈ A.layer (n+m) := by
  rw [A.mem_layer,A.bracket law,A.mem_layer.mp hx,A.mem_layer.mp hy,
    map_smul,map_smul,smul_apply,smul_smul,pow_add,mul_comm]

end GradedScale

end QINilpotent.PaperI.Estimates
