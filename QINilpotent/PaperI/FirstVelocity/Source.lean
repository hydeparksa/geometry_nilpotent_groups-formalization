module

public import QINilpotent.PaperI.FirstVelocity.Mean

/-! The mean factors through the horizontal quotient even without ergodicity. -/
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

namespace Cocycle
variable (F : Cocycle μ G d)
variable {F} [IsProbabilityMeasure μ]
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    (v : F.Velocity e θ) (r : F.Acts S)
    (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)

include v r strong

omit [FiniteDimensional ℝ L] in
theorem Velocity.mean_Ad (g : G) (x : L) :
    Q.pr 0 (mean μ (θ (e.Ad g x))) = Q.pr 0 (mean μ (θ x)) := by
  let A := (Q.pr 0).comp ((mean μ).comp θ)
  have he (y : L) : A (e.exp.symm (e.exp y)) = A y := by rw [e.exp.symm_apply_apply]
  have add (a b : G) : A (e.exp.symm (a*b)) = A (e.exp.symm a) + A (e.exp.symm b) :=
    v.mean_add Q r strong a b
  change A (e.Ad g x) = A x
  obtain ⟨y,rfl⟩ := e.exp.surjective g
  rw [← he (e.Ad _ _),e.exp_Ad,add,add,← e.neg,he,he,he,map_neg]
  abel

theorem Velocity.mean_ad (C : CentralFiltration e c) (x y : L) :
    Q.pr 0 (mean μ (θ (e.ad x y))) = 0 := by
  let A := (Q.pr 0).comp ((mean μ).comp θ)
  have hd : HasDerivAt (fun t : ℝ => A (e.Ad (e.exp (t • x)) y)) (A (e.ad x y)) 0 :=
    A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (ExpChart.ad_deriv_apply C.smooth x y)
  have hh (t : ℝ) : A (e.Ad (e.exp (t • x)) y) = A y := v.mean_Ad Q r strong _ _
  simp only [hh] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem Velocity.source (x : L) :
    Q.pr 0 (mean μ (θ (P.pr 0 x))) = Q.pr 0 (mean μ (θ x)) := by
  let A := (Q.pr 0).comp ((mean μ).comp θ)
  have hh : series C 1 ≤ LinearMap.ker A := by
    rw [series_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,w,_,rfl⟩
    exact v.mean_ad Q r strong C u w
  change A (P.pr 0 x) = A x
  rw [P.pr_apply,P.tail_zero,map_sub,LinearMap.mem_ker.mp (hh (P.mem 1 x)),sub_zero]

end Cocycle

end QINilpotent.PaperI.Scaling
