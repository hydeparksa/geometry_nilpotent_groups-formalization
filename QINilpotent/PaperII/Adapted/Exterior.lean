module

public import QINilpotent.PaperII.Adapted.Smooth
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-! The induced representation on an exterior power. The adjoint
identity follows from the mixed Gram determinant on simple vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

open exteriorPower

variable {n : ℕ}

omit [FiniteDimensional ℝ W] in
theorem wedge_induction {motive : (⋀[ℝ]^n W) → Prop} (x : ⋀[ℝ]^n W)
    (simple : ∀ v, motive (ιMulti ℝ n v))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℝ) x, motive x → motive (c • x)) : motive x := by
  have hx : x ∈ Submodule.span ℝ (range (ιMulti ℝ n (M := W))) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨v,rfl⟩ := hx; exact simple v
  | zero => exact zero
  | add x y _ _ h k => exact add x y h k
  | smul c x _ h => exact smul c x h

noncomputable def wedgeMap (n : ℕ) (A : W →L[ℝ] W) :
    (⋀[ℝ]^n W) →L[ℝ] (⋀[ℝ]^n W) :=
  (exteriorPower.map n A.toLinearMap).toContinuousLinearMap

theorem wedge_apply (A : W →L[ℝ] W) (v : Fin n → W) :
    wedgeMap n A (ιMulti ℝ n v) = ιMulti ℝ n (A ∘ v) :=
  exteriorPower.map_apply_ιMulti _ _

theorem wedge_adjoint (A : W →L[ℝ] W) (n : ℕ) :
    wedgeMap n (A†) = (wedgeMap n A)† := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x using wedge_induction with
  | simple v =>
    induction y using wedge_induction with
    | simple w =>
      simp only [wedge_apply,inner_ιMulti_ιMulti,Function.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
    | zero => simp
    | add x y h k => rw [map_add,inner_add_right,inner_add_right,h,k]
    | smul c x h => rw [map_smul,real_inner_smul_right,real_inner_smul_right,h]
  | zero => simp
  | add x y h k => rw [map_add,inner_add_left,inner_add_left,h,k]
  | smul c x h => rw [map_smul,real_inner_smul_left,real_inner_smul_left,h]

theorem wedge_smooth (n : ℕ) : ContDiff ℝ ∞ (wedgeMap (W := W) n) := by
  apply smooth_operators
  intro x
  induction x using wedge_induction with
  | simple v =>
    let f : ContinuousMultilinearMap ℝ (fun _ : Fin n => W) (⋀[ℝ]^n W) :=
      { (ιMulti ℝ n).toMultilinearMap with cont := multi_cont _ }
    simp only [wedge_apply]
    exact f.contDiff.comp (contDiff_pi.mpr fun j =>
      contDiff_id.clm_apply (contDiff_const (c := v j)))
  | zero => simp only [map_zero]; exact contDiff_const
  | add x y h k => simp only [map_add]; exact h.add k
  | smul c x h => simp only [map_smul]; exact (contDiff_const (c := c)).smul h

noncomputable def Action.exterior (ρ : Action V W) (n : ℕ) : Action V (⋀[ℝ]^n W) where
  act := {
    toFun A := wedgeMap n (ρ.act A)
    map_one' := by
      rw [map_one]
      change (exteriorPower.map n (LinearMap.id : W →ₗ[ℝ] W)).toContinuousLinearMap = _
      rw [exteriorPower.map_id]
      rfl
    map_mul' A B := by
      rw [map_mul]
      exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun
        (exteriorPower.map_comp (n := n) (ρ.act B).toLinearMap (ρ.act A).toLinearMap) x }
  smooth := (wedge_smooth n).comp ρ.smooth
  adj A := by
    change wedgeMap n (ρ.act (A†)) = _
    rw [ρ.adj,wedge_adjoint]
    rfl

end QINilpotent.PaperII.Adapted
