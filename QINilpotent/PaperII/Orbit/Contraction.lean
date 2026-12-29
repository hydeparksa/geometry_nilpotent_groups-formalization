module

public import QINilpotent.PaperII.Orbit.CompactOrbit

/-! The flow of D contracts every lowering operator by conjugation.
This gives the limit on the local chart without expanding lowered words. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

open NormedSpace

theorem turn_root (a : X ∈ rootSpace G T α) (H : T) (s : ℝ) :
    turn H.val X s = Real.exp (s * α H) • X := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  have e : SemiconjBy X (H.val + α H • 1) H.val := by
    change X * (H.val + α H • 1) = H.val * X
    rw [mul_add,mul_smul_comm,mul_one,← a.2 H,br_eq,add_sub_cancel]
  have v : X * flow (H.val + α H • 1) s = flow H.val s * X := (e.smul_right s).exp_right.eq
  rw [turn,← v,flow_shift,mul_smul_comm,smul_mul_assoc,mul_assoc,flow_pair,mul_one]

theorem turn_lower (a : X ∈ lowering G D) (s : ℝ) : turn D.val X s ∈ lowering G D := by
  unfold lowering at a
  induction a using raising_induction with
  | zero => rw [turn,mul_zero,zero_mul]; exact Submodule.zero_mem _
  | add X Y _ _ u v =>
    rw [turn,mul_add,add_mul]
    exact Submodule.add_mem _ u v
  | mem β h Y y =>
    rw [turn_root y]
    exact Submodule.smul_mem _ _ (mem_raising h y)

theorem contract_lower (a : X ∈ lowering G D) : Tendsto (turn D.val X) atTop (𝓝 0) := by
  unfold lowering at a
  induction a using raising_induction with
  | zero =>
    unfold turn
    simp only [mul_zero,zero_mul]
    exact tendsto_const_nhds
  | add X Y _ _ u v =>
    unfold turn
    simpa only [turn,mul_add,add_mul,add_zero] using u.add v
  | mem β h Y y =>
    rw [map_neg,neg_pos] at h
    have e := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg h)
    have f : turn D.val Y = fun s => Real.exp (s * β D) • Y := funext (turn_root y D)
    rw [f]
    simpa only [Function.comp_def,id_eq,zero_smul] using e.smul_const Y

theorem exp_turn (B X : V →L[ℝ] V) (s : ℝ) :
    flow B s * exp X = exp (turn B X s) * flow B s := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  have e : SemiconjBy (flow B s) X (turn B X s) := by
    change flow B s * X = turn B X s * flow B s
    rw [turn,mul_assoc,← flow_add,neg_add_cancel,flow_unit,mul_one]
  exact e.exp_right.eq

theorem contract_exp (a : X ∈ lowering G D) :
    Tendsto (fun s => exp (turn D.val X s)) atTop (𝓝 1) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  simpa only [Function.comp_def,exp_zero] using (exp_continuous.tendsto 0).comp (contract_lower a)

end QINilpotent.PaperII.Orbit
