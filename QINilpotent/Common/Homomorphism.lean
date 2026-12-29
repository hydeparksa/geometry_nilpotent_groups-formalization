module

public import QINilpotent.Common.Exponential
public import Mathlib.Topology.Instances.RealVectorSpace

/-! A continuous homomorphism in exponential coordinates is linear.
Unique roots and the product limit give additivity. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Filter Topology

variable {G H L M : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (e : ExpChart G L) (d : ExpChart H M) (f : G →* H)

theorem log_pow (x : G) (n : ℕ) : e.exp.symm (x^n) = (n : ℝ) • e.exp.symm x := by
  apply e.exp.injective
  rw [← nat_pow,e.exp.apply_symm_apply,e.exp.apply_symm_apply]

theorem root_map (x : L) {n : ℕ} (hn : 0 < n) :
    f (e.exp ((n : ℝ)⁻¹ • x)) = d.exp ((n : ℝ)⁻¹ • d.exp.symm (f (e.exp x))) := by
  have pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply d.exp.symm.injective
  rw [d.exp.symm_apply_apply,eq_inv_smul_iff₀ pos,← log_pow,← map_pow,nat_pow,
    smul_inv_smul₀ pos]

theorem hom_add (hf : Continuous f) (x y : L) :
    d.exp.symm (f (e.exp (x+y))) = d.exp.symm (f (e.exp x)) + d.exp.symm (f (e.exp y)) := by
  have : T2Space H := d.exp.symm.isEmbedding.t2Space
  have h := (hf.tendsto _).comp (e.trotter x y)
  apply d.exp.injective
  rw [d.exp.apply_symm_apply]
  apply tendsto_nhds_unique h
  apply (d.trotter _ _).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply,map_pow,map_mul,root_map e d f _ hn]

noncomputable def logHom (hf : Continuous f) : L →L[ℝ] M :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun x => d.exp.symm (f (e.exp x))
      map_zero' := by rw [e.zero,map_one,← d.zero,d.exp.symm_apply_apply]
      map_add' := hom_add e d f hf }
    (d.exp.symm.continuous.comp (hf.comp e.exp.continuous))

theorem logHom_apply (hf : Continuous f) (x : L) :
    e.logHom d f hf x = d.exp.symm (f (e.exp x)) := rfl

theorem exp_logHom (hf : Continuous f) (x : L) :
    d.exp (e.logHom d f hf x) = f (e.exp x) := d.exp.apply_symm_apply _

theorem map_line (hf : Continuous f) (x : L) (t : ℝ) :
    f (e.exp (t • x)) = d.exp (t • d.exp.symm (f (e.exp x))) := by
  rw [← exp_logHom e d f hf,map_smul,logHom_apply]

end QINilpotent.ExpChart
