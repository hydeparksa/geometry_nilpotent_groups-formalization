module

public import QINilpotent.PaperI.MotionLog.Inner

/-! Every exponential line of the inner subgroup has the two starting estimates for transport. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (Q : LayerPair d N p q B) (hn : Concentrated N θ) {J : Subgroup G}
    (inner : ∀ g ∈ J, mean μ (θ (e.exp.symm g)) ∈ N)
    (mark : ∀ ⦃g⦄, g ∈ J → ∀ ⦃k⦄, k ∈ J →
      p (mean μ (θ (e.exp.symm (g*k)))) =
        p (mean μ (θ (e.exp.symm g))) + p (mean μ (θ (e.exp.symm k))))

include mom

theorem Marked.motionAlong (X : L) (mem : ∀ t : ℝ, e.exp (t • X) ∈ J) :
    (h.innerMotion D Q hn inner mark).Along e X (p (mean μ (θ X))) := by
  have ha (t : ℝ) : p (mean μ (θ (e.exp.symm (e.exp (t • X))))) = t • p (mean μ (θ X)) := by
    rw [e.exp.symm_apply_apply,map_smul,map_smul,map_smul]
  refine ⟨mem,ha,fun l => ?_,?_⟩
  · let α := (fluct.comp θ).flip (l.comp p)
    have hm (a : L) : PolyMoments μ (α a) :=
      (PolyMoments.rows _).mp (mom a).fluctuation (l.comp p)
    refine ⟨_,(hm X).allowance,fun t ht i hi he => ?_⟩
    dsimp only
    rw [← lp_ae i ((h.innerMotion D Q hn inner mark).row_ae l _),
      h.motion_row D Q hn inner mark l _ (mem t)]
    refine (integral_bound h.acts.spatial h.strong (α := α) (fun a => (hm a).all) _
      (le_trans (by norm_num) hi) he).trans ?_
    rw [e.exp.symm_apply_apply,map_smul,size_smul,abs_of_pos ht,Real.rpow_one,mul_comm]
  · change LinearStart (fun t i => lpNorm (fun ω => corrected p q B
      (p (mean μ (θ (e.exp.symm (e.exp (t • X)))))) (F.b (e.exp (t • X)) ω)) i μ)
    simp_rw [ha]
    exact h.corrected_start mom p q B X _

end Cocycle

end QINilpotent.PaperI.Scaling
