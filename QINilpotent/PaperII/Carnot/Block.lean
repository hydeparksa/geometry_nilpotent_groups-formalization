module

public import QINilpotent.PaperII.Carnot.Smaller

/-! A bilipschitz blow-up is an automorphism and acts by a symmetry
of the triple bracket. We need the assertion on every leaf as well
as on the ambient group. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {A : G →* G} {a : V →ₗ[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem log_lift (hc : Continuous A) (hl : ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v))
    (v : V) : e.logHom e A hc (i v) = i (a v) := by
  apply e.exp.injective
  rw [e.exp_logHom]
  exact hl v

omit [FiniteDimensional ℝ V] in
theorem tensor_map (hc : Continuous A) (hl : ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v))
    (x y z : V) :
    H.tensor.T (a x) (a y) (a z) = e.logHom e A hc (H.tensor.T x y z) := by
  rw [tensor_eval,tensor_eval,ExpChart.logHom_ad H.smooth H.smooth,
    ExpChart.logHom_ad H.smooth H.smooth,H.log_lift hc hl,H.log_lift hc hl,H.log_lift hc hl]

theorem tensor_equiv (hc : Continuous A) (ha : Function.Injective A)
    (hl : ∀ v, A (H.horizontal.lift v) = H.horizontal.lift (a v)) :
    Function.Bijective a ∧ ∃ k : L ≃ₗ[ℝ] L,
      ∀ x y z, H.tensor.T (a x) (a y) (a z) = k (H.tensor.T x y z) := by
  have inj : Function.Injective (e.logHom e A hc).toLinearMap :=
    e.exp.symm.injective.comp (ha.comp e.exp.injective)
  have ia : Function.Injective a := by
    intro x y heq
    apply H.injective
    apply inj
    change e.logHom e A hc (i x) = e.logHom e A hc (i y)
    rw [H.log_lift hc hl,H.log_lift hc hl,heq]
  exact ⟨⟨ia,LinearMap.injective_iff_surjective.mp ia⟩,
    LinearEquiv.ofBijective _ ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,H.tensor_map hc hl⟩

variable [IsIsometricSMul G G] {K J : ℝ≥0} {B : G ≃ G} {x : G}

theorem block_equiv (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (h : blockAt H.horizontal B x a) :
    Function.Bijective a ∧ ∃ k : L ≃ₗ[ℝ] L,
      ∀ u v w, H.tensor.T (a u) (a v) (a w) = k (H.tensor.T u v w) := by
  obtain ⟨A,lim,_,hl⟩ := h
  have inj : Function.Injective A := by
    intro g y eq
    have le := lim.lower hi g y
    rw [eq,dist_self,mul_zero] at le
    exact dist_eq_zero.mp (le.antisymm dist_nonneg)
  exact H.tensor_equiv (lim.lip hf).continuous inj hl

variable [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (E : Submodule ℝ V)

theorem blocks_on_leaf
    (diff : ∀ (f : H.horizontal.H E ≃ H.horizontal.H E) (k j : ℝ≥0),
      LipschitzWith k f → LipschitzWith j f.symm →
      ∀ᵐ x ∂(haar : Measure (H.horizontal.H E)), ∃ a, blockAt (H.leaf E).horizontal f x a) :
    leafBlocks H.tensor (H.leaf E).horizontal := by
  intro f k j hf hi
  apply (diff f k j hf hi).mono
  rintro x ⟨a,ha⟩
  obtain ⟨bij,b,hb⟩ := (H.leaf E).block_equiv hf hi ha
  refine ⟨LinearEquiv.ofBijective a bij,ha,fun u v w => ?_⟩
  change H.tensor.T (a u).val (a v).val (a w).val = 0 ↔
    H.tensor.T u.val v.val w.val = 0
  rw [← H.leaf_tensor,← H.leaf_tensor,hb,Submodule.coe_eq_zero,Submodule.coe_eq_zero,
    map_eq_zero_iff b b.injective]

end QINilpotent.PaperII.Stratified
