module

public import QINilpotent.PaperI.ForwardConjugation.Isometry

/-! The source expansion and the raw linear estimate on directions acting trivially. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} (T : Spatial S) (strong : S.Strong)
    {α : L →ₗ[ℝ] V →ₗ[ℝ] Hilbert μ} (mom : ∀ a v, PolyMoments μ (α a v))
    {p : ℝ≥0∞}
variable (coc : ∀ g k v, R.c α S (g*k) v =
    R.c α S g v + S.T g (R.c α S k (R.T g⁻¹ v))) {D : Subgroup G}
    (triv : ∀ g ∈ D, ∀ v, R.T g v = v)
variable {c k : ℕ} (C : CentralFiltration e c)
    {U : Submodule ℝ L} (m : e.matches D U) (hu : e.ideal U)
    {X Y : L} (hk : c ≤ k) (stop : (-s.s X)^k = 0) (hy : Y ∈ U) (v : V)

noncomputable def sourceTerm (e : ExpChart G L) (X Y : L) (j : ℕ) :=
  (j.factorial : ℝ)⁻¹ • ((e.ad X)^j) Y

include hu hy in
theorem source_mem (X : L) (j : ℕ) : sourceTerm e X Y j ∈ U := by
  apply U.smul_mem
  induction j with
  | zero => rw [pow_zero]; exact hy
  | succ j ih => rw [pow_succ']; exact hu X ih

include C hk in
theorem source_conj (X Y : L) (t r : ℝ) :
    e.exp (expansion k (sourceTerm e X Y) t r) =
      e.exp (t • X) * e.exp (r • Y) * (e.exp (t • X))⁻¹ := by
  rw [← e.exp_Ad,map_smul,(Outer.prolong C hk).Ad_series]
  apply congrArg e.exp
  rw [expansion,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceTerm,smul_smul,smul_smul]
  congr 1
  ring

include R T mom strong in
omit [IsProbabilityMeasure μ] in
theorem inner_power (hY : ∀ v, s.s Y v = 0) (v : V) :
    RayPower e (fun g p => size p (R.c α S g v)) Y 1 := by
  refine ⟨_,(mom Y v).allowance,fun r hr t ht p hp he => ?_⟩
  have hh : s.s (e.exp.symm (e.exp (t • Y))) v = 0 := by
    rw [e.exp.symm_apply_apply,map_smul,LinearMap.smul_apply,hY,smul_zero]
  dsimp only
  rw [R.on_row _ hh,Real.rpow_one,mul_comm _ r]
  refine (integral_bound (e := e) (α := α.flip v) T strong (fun a => (mom a v).all) _ (le_trans (by norm_num) hp) he).trans ?_
  rw [e.exp.symm_apply_apply,map_smul,size_smul]
  exact mul_le_mul_of_nonneg_right ht (positive _ _)

omit [IsTopologicalGroup G] in
theorem RayPower.linear_cost {w : G → ℝ≥0∞ → ℝ} (h : RayPower e w Y 1) :
    Cost 1 (fun t => w (e.exp (t • Y))) := by
  obtain ⟨K,hK,hh⟩ := h
  exact ⟨K,hK,fun r hr => hh r hr r (by rw [abs_of_pos (by linarith : 0 < r)])⟩

end QINilpotent.PaperI.Scaling
