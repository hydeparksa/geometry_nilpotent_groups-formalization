module

public import QINilpotent.PaperI.HessianContinuity.Ray

/-! A local product of exponential rays is continuous in all moments. The derivative of the chart can be prescribed by an additive decomposition. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] {F : Cocycle μ G d} (v : F.Velocity e θ)

open scoped ContDiff

def admissible (F : Cocycle μ G d) (e : ExpChart G L) (A : L →L[ℝ] L) :=
  ∃ f : L → L, f 0 = 0 ∧ ContDiff ℝ ∞ f ∧ HasFDerivAt f A 0 ∧
    MomentLimit μ (𝓝 0) (fun x => F.b (e.exp (f x))) 0

omit [IsTopologicalGroup H] in
include v in
theorem admissible_ray (l : L →L[ℝ] ℝ) (a : L) : admissible F e (l.smulRight a) := by
  refine ⟨_,map_zero _,(l.smulRight a).contDiff,(l.smulRight a).hasFDerivAt,?_⟩
  have t := l.continuous.tendsto 0
  rw [map_zero] at t
  exact (ray_limit (v a)).comp t

include Q in
theorem admissible_add (law : smoothLaw e) {A B : L →L[ℝ] L}
    (h : admissible F e A) (k : admissible F e B) : admissible F e (A + B) := by
  obtain ⟨f,hf,cf,df,mf⟩ := h
  obtain ⟨g,hg,cg,dg,mg⟩ := k
  refine ⟨fun x => e.product (f x,g x),?_,law.comp (cf.prodMk cg),?_,?_⟩
  · simp [hf,hg,ExpChart.product,e.zero,e.exp.symm_apply_eq.mpr e.zero.symm]
  · have H : HasFDerivAt e.product (fderiv ℝ e.product 0) (f 0,g 0) := by
      rw [hf,hg]
      exact e.smooth.hasFDerivAt
    apply (H.comp 0 (df.prodMk dg)).congr_fderiv
    ext x
    exact e.product_derivative _ _
  · have sh := mg.shift (fun x => F.mp (e.exp (f x)))
    have hh := ((limit_zero mf).pair (limit_zero sh)).poly (Cocycle.product_poly Q)
    have z : d.product (0,0) = 0 := by
      simp [ExpChart.product,d.zero,d.exp.symm_apply_eq.mpr d.zero.symm]
    have hm := hh.error
    simp only [z,sub_zero] at hm
    apply hm.congr
    apply Eventually.of_forall
    intro x
    simp only [ExpChart.product,e.exp.apply_symm_apply]
    exact (F.rule _ _).symm

end QINilpotent.PaperI.Powers
