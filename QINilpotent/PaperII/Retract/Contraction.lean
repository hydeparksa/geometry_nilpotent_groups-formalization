module

public import QINilpotent.PaperII.Retract.Exposed

/-! Subtract the largest horizontal eigenvalue. The resulting
flow converges in operator norm to the projection on the exposed space. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F : Submodule ℝ V} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem operator_limit {f : ℝ → V →L[ℝ] V} {P : V →L[ℝ] V}
    (h : ∀ x, Tendsto (fun u => f u x) atTop (𝓝 (P x))) :
    Tendsto f atTop (𝓝 P) := by
  let b := Module.finBasis ℝ V
  let r : (Fin (finrank ℝ V) → V) →ₗ[ℝ] (V →L[ℝ] V) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have eq (A : V →L[ℝ] V) : r (fun j => A (b j)) = A := by
    have d : b.constr ℝ (fun j => A (b j)) = A.toLinearMap :=
      b.ext (fun j => b.constr_basis ℝ _ j)
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun d v
  have d : Tendsto (fun u j => f u (b j)) atTop (𝓝 (fun j => P (b j))) :=
    tendsto_pi_nhds.mpr fun j => h (b j)
  simpa only [Function.comp_def,eq] using (r.continuous_of_finiteDimensional.tendsto _).comp d

theorem Exposes.contract (f : Exposes D r S) (t : Commuting G T) :
    Tendsto (flow (D.val + (-r) • 1)) atTop (𝓝 (faceSpace S).starProjection) := by
  apply operator_limit
  intro x
  induction x using t.weight_induction with
  | zero =>
    simp only [map_zero]
    exact tendsto_const_nhds
  | add y z a b =>
    simp only [map_add]
    exact a.add b
  | mem μ y hy =>
    have eq (u : ℝ) : flow (D.val + (-r) • 1) u y = Real.exp (u * (μ D-r)) • y := by
      apply flow_eigen
      rw [add_apply,smul_apply,mem_hSpace.mp hy D,sub_eq_add_neg,add_smul]
      rfl
    simp only [eq]
    by_cases hz : y = 0
    · simp [hz]
    have m := mem_weights.mpr ⟨_,hy,hz⟩
    rcases (f.bound μ m).eq_or_lt with h|h
    · have a := in_face ((f.on_face μ m).mpr h) hy
      simp only [h,sub_self,mul_zero,Real.exp_zero,one_smul,Submodule.starProjection_eq_self_iff.mpr a]
      exact tendsto_const_nhds
    · have a := off_face t (mt (f.on_face μ m).mp h.ne) hy
      rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr a]
      have d := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr h))
      simpa only [Function.comp_def,id_eq,zero_smul] using d.smul_const y

theorem Exposes.full_eigenspace (f : Exposes D r S) (t : Torus G T) :
    x ∈ faceSpace S ↔ D.val x = r • x := by
  refine ⟨f.eigen,fun a => ?_⟩
  have d := (ContinuousLinearMap.apply ℝ V x).continuous.continuousAt.tendsto.comp (f.contract t.toCommuting)
  have fixed (u : ℝ) : flow (D.val + (-r) • 1) u x = x := by
    rw [flow_shift,smul_apply,flow_eigen a,mul_neg,Real.exp_neg,inv_smul_smul₀ (Real.exp_ne_zero _)]
  rw [← Submodule.starProjection_eq_self_iff]
  apply tendsto_nhds_unique d
  change Tendsto (fun u => flow (D.val + (-r) • 1) u x) atTop (𝓝 x)
  simp only [fixed]
  exact tendsto_const_nhds

end QINilpotent.PaperII.Retract
