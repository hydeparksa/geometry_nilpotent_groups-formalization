module

public import QINilpotent.PaperII.MatrixGroup.Tangent

/-! No small transverse exponentials. A sequence of such logarithms
would give a unit vector both transverse and tangent to the group. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

open NormedSpace

theorem ClosedGroup.direction (hg : ClosedGroup G) {l : Filter ℕ} [l.NeBot]
    {f : ℕ → V →L[ℝ] V} (h : ∀ n, exp (f n) ∈ operators G)
    (hf : Tendsto f l (𝓝 0)) (hd : Tendsto (fun n => ‖f n‖⁻¹ • f n) l (𝓝 X)) :
    X ∈ alg G := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  have pos (s : ℝ) (hs : 0 ≤ s) : flow X s ∈ operators G := by
    let r (n : ℕ) := s * ‖f n‖⁻¹
    let k (n : ℕ) := ⌊r n⌋₊
    have err : Tendsto (fun n => (r n - (k n : ℝ)) • f n) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto (fun n => ‖f n‖) l (𝓝 0)
        from by simpa using hf.norm)
      intro n
      have he : (k n : ℝ) ≤ r n := Nat.floor_le (by unfold r; positivity)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        unfold k
        linarith [Nat.sub_one_lt_floor (r n)])
    have a : Tendsto (fun n => (k n : ℝ) • f n) l (𝓝 (s • X)) := by
      simpa only [smul_smul,sub_smul,sub_sub_cancel,sub_zero,r] using (hd.const_smul s).sub err
    apply hg.limit ((exp_continuous.tendsto _).comp a) _ (flow_det X s)
    apply Eventually.of_forall
    intro n
    rw [Function.comp_apply,Nat.cast_smul_eq_nsmul,exp_nsmul]
    exact powers_mem (h _) _
  apply mem_alg
  intro t
  rcases le_total 0 t with ht|ht
  · exact pos t ht
  · simpa only [neg_neg] using flow_neg_mem (pos (-t) (neg_nonneg.mpr ht))

theorem ClosedGroup.transverse (hg : ClosedGroup G) {T : Submodule ℝ (V →L[ℝ] V)}
    (ht : Disjoint T (alg G)) :
    ∀ᶠ X in 𝓝 (0 : V →L[ℝ] V), X ∈ T → exp X ∈ operators G → X = 0 := by
  by_contra he
  have hc : (0 : V →L[ℝ] V) ∈ closure {Y | Y ∈ T ∧ exp Y ∈ operators G ∧ Y ≠ 0} := by
    apply mem_closure_iff_frequently.mpr
    simpa only [mem_ofPred_eq,not_imp] using not_eventually.mp he
  obtain ⟨f,hf,lim⟩ := mem_closure_iff_seq_limit.mp hc
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let d (n : ℕ) := ‖f n‖⁻¹ • f n
  have dn (n) : ‖d n‖ = 1 := by
    unfold d
    rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf n).2.2)
  obtain ⟨Y,hY⟩ := compact_limit u (a := d) (R := 1) (.of_forall fun n => (dn n).le)
  have m := hg.direction (fun n => (hf n).2.1) (lim.mono_left (Ultrafilter.of_le _)) hY
  have t := T.isClosed_of_finiteDimensional.mem_of_tendsto hY
    (.of_forall fun n => T.smul_mem _ (hf n).1)
  have eq := tendsto_nhds_unique hY.norm (tendsto_const_nhds.congr (fun n => (dn n).symm))
  rw [Submodule.disjoint_def.mp ht Y t m,norm_zero] at eq
  exact zero_ne_one eq

end QINilpotent.PaperII.MatrixGroup
