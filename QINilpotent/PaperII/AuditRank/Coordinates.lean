module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Analysis.Complex.Basic

/-! Real coordinates of the complexification detect membership of each layer and commute with bracketing by a real vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Rank
open Module Set LieAlgebra
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {P Q : Submodule ℝ L} {x : ℂ ⊗[ℝ] L}

noncomputable def part (p : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] L) →ₗ[ℝ] L :=
  TensorProduct.lift (p.smulRight LinearMap.id)

theorem part_tmul (p : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (v : L) : part p (z ⊗ₜ[ℝ] v) = p z • v :=
  TensorProduct.lift.tmul z v

theorem separate (x : ℂ ⊗[ℝ] L) :
    (1:ℂ) ⊗ₜ[ℝ] part Complex.reLm x + Complex.I ⊗ₜ[ℝ] part Complex.imLm x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    rw [part_tmul,part_tmul,← TensorProduct.smul_tmul,← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    change ((z.re:ℂ) * 1 + (z.im:ℂ) * Complex.I) ⊗ₜ[ℝ] v = _
    rw [mul_one,Complex.re_add_im]
  | add x y a b =>
    rw [map_add,map_add,TensorProduct.tmul_add,TensorProduct.tmul_add,
      add_add_add_comm,a,b]

theorem part_mem (h : x ∈ P.baseChange ℂ) (p : ℂ →ₗ[ℝ] ℝ) : part p x ∈ P := by
  rw [Submodule.baseChange_eq_span] at h
  suffices z : ∀ c : ℂ, part p (c • x) ∈ P by simpa only [one_smul] using z 1
  induction h using Submodule.span_induction with
  | zero => intro c; simp
  | add a b _ _ ha hb => intro c; rw [smul_add,map_add]; exact P.add_mem (ha _) (hb _)
  | smul a b _ u => intro c; rw [smul_smul]; exact u _
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    intro c
    change part p (c • ((1:ℂ) ⊗ₜ[ℝ] v)) ∈ P
    rw [TensorProduct.smul_tmul',part_tmul]
    exact P.smul_mem _ hv

theorem disjoint (h : Disjoint P Q) : Disjoint (P.baseChange ℂ) (Q.baseChange ℂ) := by
  refine Submodule.disjoint_def.mpr fun x a b => ?_
  have t (p : ℂ →ₗ[ℝ] ℝ) : part p x = 0 :=
    Submodule.disjoint_def.mp h _ (part_mem a p) (part_mem b p)
  simpa only [t,TensorProduct.tmul_zero,add_zero] using (separate x).symm

theorem part_bracket (p : ℂ →ₗ[ℝ] ℝ) (x : ℂ ⊗[ℝ] L) (y : L) :
    part p ⁅x,(1:ℂ) ⊗ₜ[ℝ] y⁆ = ⁅part p x,y⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => rw [ExtendScalars.bracket_tmul,mul_one,part_tmul,part_tmul,smul_lie]
  | add x y a b => rw [add_lie,map_add,map_add,add_lie,a,b]

end QINilpotent.PaperII.Audit.Rank
