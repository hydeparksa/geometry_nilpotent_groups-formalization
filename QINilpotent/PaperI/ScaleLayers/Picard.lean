module

public import QINilpotent.PaperI.ScaleLayers.Gain

/-! Picard iteration closes after c steps. All the intermediate expressions are polynomials in the two scaled arguments and the inverse scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

abbrev Args (L : Type*) := ℝ × L × L

theorem picard (k : ℕ) :
    ∃ f : Args L × ℝ → L, PolynomialMap f ∧ ∀ t : ℝ, t ≠ 0 → ∀ x y : L, ∀ s : ℝ,
      f ((t,P.dil t x,P.dil t y),s) - P.dil t (e.product (x,s • y)) ∈ series C k := by
  induction k with
  | zero => exact ⟨_,.const 0,fun _ _ _ _ _ => Submodule.mem_top⟩
  | succ k ih =>
    obtain ⟨f,hf,err⟩ := ih
    have X : PolynomialMap (fun p : Args L => p.2.1) :=
      (PolynomialMap.linear (LinearMap.snd ℝ ℝ (L × L))).map (LinearMap.fst ℝ L L)
    have A := PolynomialMap.linear (LinearMap.fst ℝ (Args L) ℝ)
    have T : PolynomialMap (fun p : Args L × ℝ => p.1.1) := A.map (LinearMap.fst ℝ ℝ _)
    have Y : PolynomialMap (fun p : Args L × ℝ => p.1.2.2) :=
      (A.map (LinearMap.snd ℝ ℝ (L × L))).map (LinearMap.snd ℝ _ _)
    obtain ⟨g,hg,h0,dg⟩ := (P.poly_velocity T hf Y).primitive X
    refine ⟨g,hg,fun t ht x y s => ?_⟩
    let a : Args L := (t,P.dil t x,P.dil t y)
    have der (r : ℝ) := (dg a r).fun_sub
      ((P.dil t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (product_der C x y r))
    have step := derivative_mem_submodule der
      (N := series C (k+1)) (fun r => P.velocity_gain ht (err t ht x y r) y) s
    simp only [Function.comp_def,LinearMap.coe_toContinuousLinearMap',h0,zero_smul] at step
    have z : e.product (x,0) = x := by simp [ExpChart.product,e.zero]
    simpa only [a,z,sub_self,sub_zero] using step

end Split

end QINilpotent.PaperI.Scaling
