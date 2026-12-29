module

public import QINilpotent.PaperII.MatrixGroup.Generation

/-! Linear equations on a neighbourhood extend to the component. The
span of the neighbourhood is closed under right multiplication by tangent
vectors, hence by their exponentials. No analytic continuation is required. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)} {P Q R : (V →L[ℝ] V) → Prop}

theorem deriv_mem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {M : Submodule ℝ W} {f : ℝ → W} {x : W}
    (d : HasDerivAt f x 0) (h : ∀ᶠ s in 𝓝 0, f s ∈ M) : x ∈ M := by
  apply M.isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp d)
  filter_upwards [h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))] with s hs
  rw [zero_add]
  exact M.smul_mem _ (M.sub_mem hs h.self_of_nhds)

theorem series_mem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {M : Submodule ℝ W} {f : ℕ → W} {x : W}
    (d : HasSum f x) (h : ∀ n, f n ∈ M) : x ∈ M :=
  M.isClosed_of_finiteDimensional.mem_of_tendsto d
    (.of_forall fun _ => M.sum_mem (fun j _ => h j))

theorem right_flow_mem (m : A ∈ T) (h : ∀ B ∈ T, B * X ∈ T) (t : ℝ) :
    A * flow X t ∈ T := by
  have p (n : ℕ) : A * (t • X)^n ∈ T := by
    induction n with
    | zero => rwa [pow_zero,mul_one]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_smul_comm]
      exact T.smul_mem _ (h _ ih)
  apply series_mem ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)).mul_left A)
  intro n
  rw [mul_smul_comm]
  exact T.smul_mem _ (p n)

/-- A linear condition on a representation extends from an open
neighbourhood of the identity. Only its behaviour on one-parameter
subgroups enters the proof. -/
theorem ClosedGroup.linear_image (hg : ClosedGroup G)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (f : (V →L[ℝ] V) → W →L[ℝ] W)
    (line : ∀ X ∈ alg G, ∃ Y, ∀ B ∈ operators G, ∀ t, f (B * flow X t) = f B * flow Y t)
    {M : Submodule ℝ (W →L[ℝ] W)}
    (h : ∀ᶠ B in 𝓝 1, B ∈ operators G → f B ∈ M) (a : A ∈ principal G) : f A ∈ M := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  let S := f '' (ball 1 r ∩ operators G)
  let N := Submodule.span ℝ S
  have m : f 1 ∈ N := Submodule.subset_span (s := S) ⟨_,⟨mem_ball_self hr,one_mem G⟩,rfl⟩
  have u : N ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B,hB,rfl⟩
    exact sub hB.1 hB.2
  apply u
  refine hg.generate (P := fun B => f B ∈ N) m ?_ a
  intro B b v X x t
  obtain ⟨Y,y⟩ := line X x
  rw [y B (principal_sub G b)]
  apply right_flow_mem v _ t
  intro C hC
  unfold N at hC
  induction hC using Submodule.span_induction with
  | zero => rw [zero_mul]; exact N.zero_mem
  | add C D _ _ u v => rw [add_mul]; exact N.add_mem u v
  | smul r C _ u => rw [smul_mul_assoc]; exact N.smul_mem _ u
  | mem C hC =>
    obtain ⟨C,c,rfl⟩ := hC
    apply deriv_mem ((flow_deriv_zero Y).const_mul (f C))
    have l := ((flow_deriv_zero X).const_mul C).continuousAt.tendsto
    simp only [flow_unit,mul_one] at l
    filter_upwards [l.eventually (isOpen_ball.eventually_mem c.1)] with s hs
    exact Submodule.subset_span (s := S)
      ⟨_,⟨hs,operators_mul c.2 (hg.line x s)⟩,y _ c.2 s⟩

theorem ClosedGroup.linear (hg : ClosedGroup G) (h : ∀ᶠ B in 𝓝 1, B ∈ operators G → B ∈ T)
    (a : A ∈ principal G) : A ∈ T :=
  hg.linear_image id (fun X _ => ⟨X,fun _ _ _ => rfl⟩) h a

end QINilpotent.PaperII.MatrixGroup
