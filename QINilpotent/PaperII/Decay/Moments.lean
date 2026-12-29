module

public import QINilpotent.PaperII.Decay.Dimension

/-! Polynomial moments on a metric ball. This ball is connected
by dilation to the identity, so the polynomial representation is
valid on the whole test domain. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} {k : Test e Ω →ₗ[ℝ] L}
    [FiniteDimensional ℝ V]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

include H in
omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem connected_ball {r : ℝ} (hr : 0 < r) : IsConnected (ball (1 : G) r) := by
  refine ⟨⟨1,mem_ball_self hr⟩,?_⟩
  suffices h : ball (1 : G) r ⊆ connectedComponentIn (ball (1 : G) r) 1 by
    exact (h.antisymm (connectedComponentIn_subset _ _)).symm ▸ isPreconnected_connectedComponentIn
  intro x hx
  let f := fun t : ℝ => e.exp (∑ j ∈ Finset.range c, t^(j+1) • H.layer j (e.exp.symm x))
  have cf : Continuous f := e.exp.continuous.comp (continuous_finsetSum _ fun _ _ =>
    (continuous_id.pow _).smul continuous_const)
  have f0 : f 0 = 1 := by simp [f,e.zero]
  have f1 : f 1 = x := by simp only [f,one_pow,one_smul,H.sum_layers,e.exp.apply_symm_apply]
  have sub : f '' Icc 0 1 ⊆ ball (1 : G) r := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,f0]
      exact mem_ball_self hr
    have eq : f t = D.δ t x := by
      rw [← e.exp.apply_symm_apply (D.δ t x),Stratified.log_scale h,← H.sum_layers
        (D.linear e t (e.exp.symm x))]
      simp only [f,H.layer_scale _ h]
    rw [eq,mem_ball,← map_one (D.δ t),D.scale h]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hx
  exact (isPreconnected_Icc.image f cf.continuousOn).subset_connectedComponentIn
    ⟨0,left_mem_Icc.mpr zero_le_one,f0⟩ sub ⟨1,right_mem_Icc.mpr zero_le_one,f1⟩

noncomputable def moment {n : ℕ} (p : polys L n) : Functional e Ω where
  toFun ζ := ∫ x, ζ.val x • p.val (e.exp.symm x) ∂μ
  map_add' := by
    intro ζ η
    have cp := (show Poly n p.val from p.property).smooth.continuous
    have int (φ : Test e Ω) : Integrable (fun x => φ.val x • p.val (e.exp.symm x)) μ :=
      ((test_cont φ).smul (cp.comp e.exp.symm.continuous)).integrable_of_hasCompactSupport
        (test_compact φ).smul_right
    simp only [Submodule.coe_add,Pi.add_apply,add_smul,integral_add (int ζ) (int η)]
  map_smul' := by
    intro t ζ
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_assoc,integral_smul,RingHom.id_apply]

noncomputable def moments (e : ExpChart G L) (Ω : Set G) (n : ℕ) :
    Test e Ω →ₗ[ℝ] (Fin (finrank ℝ (polys L n)) → ℂ) :=
  LinearMap.pi fun j => moment μ (Module.finBasis ℝ (polys L n) j)

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem moment_chart {n : ℕ} (p : polys L n) (ζ : Test e Ω) [MeasurableSpace L] [BorelSpace L] :
    moment μ p ζ = ∫ y, value ζ y • p.val y ∂μ.map e.exp.symm := by
  change (∫ x, ζ.val x • p.val (e.exp.symm x) ∂μ) = _
  rw [integral_chart μ e]
  simp only [e.exp.symm_apply_apply,value]

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem moment_zero {n : ℕ} {ζ : Test e Ω} (h : moments μ e Ω n ζ = 0)
    (p : polys L n) : moment μ p ζ = 0 := by
  have int (q : polys L n) : Integrable (fun x => ζ.val x • q.val (e.exp.symm x)) μ :=
    ((test_cont ζ).smul ((show Poly n q.val from q.property).smooth.continuous.comp
      e.exp.symm.continuous)).integrable_of_hasCompactSupport (test_compact ζ).smul_right
  induction p using FiniteType.Frame.extend_basis (Module.finBasis ℝ (polys L n)) with
  | zero => simp [moment]
  | base j => exact congrFun h j
  | add p q a b =>
    simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,Pi.add_apply,smul_add,
      integral_add (int p) (int q)]
    exact (congrArg₂ (· + ·) a b).trans (zero_add _)
  | smul t p a =>
    simp only [moment,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_comm _ t,integral_smul]
    exact (congrArg (t • ·) a).trans (smul_zero _)

theorem moment_order (hs : H.tensor.first = ⊥) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∀ k : Test e (ball (1 : G) r) →ₗ[ℝ] L, Contact H k →
      ∀ ζ, moments μ e (ball (1 : G) r) n ζ = 0 → H.first (k ζ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  obtain ⟨n,d⟩ := contact_polynomial H (μ.map e.exp.symm) isOpen_ball (connected_ball H hr) hs
  refine ⟨n,fun k h ζ hz => ?_⟩
  apply Forms.form_sep
  intro l
  obtain ⟨p,hp,_,eq⟩ := d k h l.toLinearMap
  have m := moment_zero μ hz (⟨p,hp⟩ : polys L n)
  rw [moment_chart] at m
  rw [map_zero]
  exact Complex.ofReal_eq_zero.mp ((eq ζ).trans m)

end QINilpotent.PaperII.Decay
