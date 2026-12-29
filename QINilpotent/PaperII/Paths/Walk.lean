module

public import QINilpotent.PaperII.Paths.Families
public import QINilpotent.PaperII.Paths.Forcing
public import QINilpotent.PaperII.Paths.Words

/-! Integrate a differential inequality along a horizontal word.
The error at the endpoint is measured in the initial point. The
same estimate applies to a displacement, its higher part and
translation differences. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Horizontal e D V} {w : G → G → E} {f : G → ℝ}
    {a T r s R A C : ℝ} {n : ℕ}

structure PathControl (μ : Measure G) (P : Horizontal e D V)
    (w : G → G → E) (f : G → ℝ) (r a T A C : ℝ) : Prop where
  start : ∀ g, w g 1 = 0
  cont : ∀ y, Continuous (fun g => w g y)
  lip : ∀ g, LocallyLipschitz (w g)
  bound : ∀ (z : G) (v : V), ‖v‖ ≤ a → ∀ᵐ g ∂μ, ∀ᵐ t : ℝ,
    let y := z * e.exp (t • P.incl v)
    y ∈ ball (1 : G) T → ∃ d : E,
      HasDerivAt (Stratified.along e (P.incl v) (w g) z) d t ∧
        ‖d‖^2 ≤ A * ‖w g y‖^2 + C * (f g + f (g * D.δ r y))

noncomputable def factor (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => Real.exp (A+1) * (factor A n + 2)

theorem factor_nonneg (A : ℝ) (n : ℕ) : 0 ≤ factor A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [factor]; positivity

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [SecondCountableTopology G]
  [IsIsometricSMul G G] [IsTopologicalGroup G] in
theorem PathControl.square (h : PathControl μ P w f r a T A C) (y : G) (s : ℝ) :
    IntegrableOn (fun g => ‖w g y‖^2) (ball (1 : G) s) μ :=
  (((h.cont y).norm.pow 2).continuousOn.integrableOn_compact
    (compact_ball_one D s)).mono_set ball_subset_closedBall

variable [IsMulRightInvariant μ]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem PathControl.step (h : PathControl μ P w f r a T A C) (hf : LocalField μ f)
    (hn : ∀ x, 0 ≤ f x) (hr : 0 < r) (ha : 0 ≤ A) (hc : 0 ≤ C) (hs : s + r*T ≤ R)
    {z : G} {v : V} (hv : ‖v‖ ≤ a)
    (inside : ∀ t ∈ Ioc (0 : ℝ) 1, z * e.exp (t • P.incl v) ∈ ball (1 : G) T) :
    (∫ g in ball (1 : G) s, ‖w g (z * P.lift v)‖^2 ∂μ) ≤
      Real.exp (A+1) * ((∫ g in ball (1 : G) s, ‖w g z‖^2 ∂μ) + C * (2 * mass μ f R)) := by
  let l (t : ℝ) := z * e.exp (t • P.incl v)
  have cl : Continuous l := continuous_const.mul (e.exp.continuous.comp
    (continuous_id.smul continuous_const))
  obtain ⟨_,lp⟩ := path_lip P z v
  have ll : LocallyLipschitz l := by
    have eq : path P z v = l := by funext t; simp [l,path,Horizontal.lift]
    exact eq ▸ lp.locallyLipschitz
  let u (g : G) (t : ℝ) := C * (f g + f (g * D.δ r (l t)))
  have i₁ := curve_integrable D μ hf ((D.continuous hr).comp cl) s
  have i₀ := curve_integrable D μ hf (continuous_const (y := (1 : G))) s
  simp only [mul_one] at i₀
  have hi : Integrable (Function.uncurry u)
      ((μ.restrict (ball (1 : G) s)).prod (volume.restrict (Ioc 0 1))) :=
    (i₀.fun_add i₁).const_mul C
  have q := average_gronwall (w := fun g t => w g (l t)) ha
    (fun g => (h.lip g).comp ll) (h.square (l 0) s) (h.square (l 1) s) hi
    (fun _ _ => mul_nonneg hc (add_nonneg (hn _) (hn _)))
    (fun t ht => forcing_bound D μ hf hn hc hr (inside t ht) hs)
    ((ae_restrict_of_ae (h.bound z v hv)).mono fun g hg =>
      ((ae_restrict_of_ae hg).and (ae_restrict_mem measurableSet_Ioc)).mono
        fun t ht => ht.1 (inside t ht.2))
  simpa only [l,Horizontal.lift,one_smul,zero_smul,e.zero,mul_one] using q

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem PathControl.word (h : PathControl μ P w f r a T A C) (hf : LocalField μ f)
    (hn : ∀ x, 0 ≤ f x) (hr : 0 < r) (ha : 0 ≤ A) (hc : 0 ≤ C) (hs : s + r*T ≤ R)
    (hp : 0 ≤ a) (sub : words P a n ⊆ ball (1 : G) T)
    {x : G} (hx : x ∈ words P a n) :
    (∫ g in ball (1 : G) s, ‖w g x‖^2 ∂μ) ≤ factor A n * C * mass μ f R := by
  induction n generalizing x with
  | zero =>
    rw [show x = 1 from hx]
    simp [h.start,factor]
  | succ n ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := hx
    have inside (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        z * e.exp (t • P.incl v) ∈ ball (1 : G) T := by
      rw [← P.incl.map_smul]
      apply sub
      apply words_step hz
      rw [norm_smul,Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
    refine (h.step hf hn hr ha hc hs hv inside).trans ?_
    have ih' := ih ((words_length hp (Nat.le_succ n)).trans sub) hz
    refine (mul_le_mul_of_nonneg_left (add_le_add_left ih' _) (Real.exp_pos _).le).trans_eq ?_
    rw [factor]
    ring

end QINilpotent.PaperII.Energy
