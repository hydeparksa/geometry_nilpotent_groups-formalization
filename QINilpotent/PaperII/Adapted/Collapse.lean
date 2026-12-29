module

public import QINilpotent.PaperII.Adapted.Minimising

/-! A bounded normalisation of escaping frames limits to a singular
operator. Passing to a midpoint preserves its kernel and adds the
inverse image of the kernel under the chosen automorphism. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

variable {u : Ultrafilter ℕ} {a b : ℕ → V →L[ℝ] V} {t : ℕ → ℝ}
    {X Y : V →L[ℝ] V}

theorem compact_limit (u : Ultrafilter ℕ) {a : ℕ → V →L[ℝ] V} {R : ℝ}
    (h : ∀ᶠ n in (u : Filter ℕ), ‖a n‖ ≤ R) :
    ∃ X, Tendsto a (u : Filter ℕ) (𝓝 X) := by
  obtain ⟨X,_,l⟩ := (isCompact_closedBall (0 : V →L[ℝ] V) R).ultrafilter_le_nhds'
    (u.map a) (Ultrafilter.mem_map.mpr (by
      change ∀ᶠ n in (u : Filter ℕ), a n ∈ closedBall 0 R
      simpa only [mem_closedBall,dist_zero_right] using h))
  exact ⟨X,by rwa [Ultrafilter.coe_map] at l⟩

theorem singular [Nontrivial V] (ha : ∀ n, Unimodular (a n))
    (ht : Tendsto t (u : Filter ℕ) (𝓝 0)) (hx : Tendsto (fun n => t n • a n) (u : Filter ℕ) (𝓝 X)) :
    LinearMap.ker X.toLinearMap ≠ ⊥ := by
  have eq (n) : |(t n • a n).det| = |t n| ^ finrank ℝ V := by
    change |LinearMap.det (t n • (a n).toLinearMap)| = _
    rw [LinearMap.det_smul,abs_mul,abs_pow,show |LinearMap.det (a n).toLinearMap| = 1 from ha n,mul_one]
  have z := (ContinuousLinearMap.continuous_det.abs.tendsto X).comp hx
  have y := ht.abs.pow (finrank ℝ V)
  simp only [abs_zero,zero_pow (show 0 < finrank ℝ V from Module.finrank_pos).ne'] at y
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp
  exact abs_eq_zero.mp (tendsto_nhds_unique z (y.congr fun n => (eq n).symm))

omit [FiniteDimensional ℝ V] in
theorem midpoint_norm {A x y : V →L[ℝ] V}
    (h : ∀ v, ‖y v‖^2 ≤ ‖x v‖ * ‖x (A v)‖) : ‖y‖ ≤ ‖x‖ * (1 + ‖A‖) := by
  refine y.opNorm_le_bound (by positivity) fun v => ?_
  apply le_of_sq_le_sq _ (by positivity)
  have e := (h v).trans (mul_le_mul (x.le_opNorm v)
    ((x.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)))
    (norm_nonneg _) (by positivity))
  calc
    _ ≤ _ := e
    _ = (‖x‖*‖v‖)^2 * ‖A‖ := by ring
    _ ≤ (‖x‖*‖v‖)^2 * (1+‖A‖)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg A]) (sq_nonneg _)
    _ = _ := by ring

theorem midpoint_limit (A : V →L[ℝ] V)
    (hx : Tendsto (fun n => t n • a n) (u : Filter ℕ) (𝓝 X))
    (h : ∀ n v, ‖b n v‖^2 ≤ ‖a n v‖ * ‖a n (A v)‖) :
    ∃ Y : V →L[ℝ] V, Tendsto (fun n => t n • b n) (u : Filter ℕ) (𝓝 Y) ∧
      ∀ v, ‖Y v‖^2 ≤ ‖X v‖ * ‖X (A v)‖ := by
  have sq (n : ℕ) (v : V) :
      ‖(t n • b n) v‖^2 ≤ ‖(t n • a n) v‖ * ‖(t n • a n) (A v)‖ := by
    change ‖t n • b n v‖^2 ≤ ‖t n • a n v‖ * ‖t n • a n (A v)‖
    simp only [norm_smul,mul_pow]
    exact (mul_le_mul_of_nonneg_left (h n v) (sq_nonneg ‖t n‖)).trans_eq (by ring)
  obtain ⟨R,hr⟩ := hx.norm.isBoundedUnder_le.eventually_le
  obtain ⟨Y,hy⟩ := compact_limit u (a := fun n => t n • b n) (R := R * (1 + ‖A‖))
    (hr.mono fun n hn => (midpoint_norm (sq n)).trans (mul_le_mul_of_nonneg_right hn (by positivity)))
  have app {Z : V →L[ℝ] V} {c : ℕ → V →L[ℝ] V} (v : V) (l : Tendsto c (u : Filter ℕ) (𝓝 Z)) :
      Tendsto (fun n => ‖c n v‖) (u : Filter ℕ) (𝓝 ‖Z v‖) :=
    (((ContinuousLinearMap.apply ℝ V v).continuous.tendsto Z).comp l).norm
  exact ⟨Y,hy,fun v => le_of_tendsto_of_tendsto ((app v hy).pow 2)
    ((app v hx).mul (app (A v) hx)) (Eventually.of_forall fun n => sq n v)⟩

end QINilpotent.PaperII.Adapted
