module

public import QINilpotent.PaperII.MatrixGroup.Bracket

/-! The orthogonal subgroup and its identity component are compact.
The determinant identity excludes singular limits in the ambient space. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

noncomputable def K (G : Subgroup (V ≃ₗ[ℝ] V)) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {a | a ∈ G ∧ (operator a)† = operator a⁻¹}
  one_mem' := ⟨G.one_mem,by rw [inv_one,op_one]; exact star_one _⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨G.mul_mem ha.1 hb.1,by rw [op_mul,adj_mul,ha.2,hb.2,mul_inv_rev,op_mul]⟩
  inv_mem' := by
    intro a ha
    exact ⟨G.inv_mem ha.1,by rw [inv_inv,← ha.2,ContinuousLinearMap.adjoint_adjoint]⟩

theorem K_le (G : Subgroup (V ≃ₗ[ℝ] V)) : K G ≤ G := fun _ h => h.1

theorem mem_K : A ∈ operators (K G) ↔ A ∈ operators G ∧ A† * A = 1 := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨mem_operators.mpr h.1,by rw [h.2,inv_op]⟩
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    refine ⟨a,⟨ha,?_⟩,rfl⟩
    have e := congrArg (· * operator a⁻¹) h
    simpa only [mul_assoc,op_inv,one_mul,mul_one] using e

theorem adj_K (h : A ∈ operators (K G)) : A† ∈ operators (K G) := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [ha.2]
  exact mem_operators.mpr ((K G).inv_mem ha)

theorem K_mul_adj (h : A ∈ operators (K G)) : A * A† = 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [ha.2,op_inv]

theorem orthogonal_norm (h : A† * A = 1) (x : V) : ‖A x‖ = ‖x‖ := by
  have e : ‖A x‖^2 = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_right]
    change ⟪x,(A† * A) x⟫ = _
    rw [h]
    exact real_inner_self_eq_norm_sq _
  nlinarith [norm_nonneg (A x),norm_nonneg x]

theorem ClosedGroup.compact (hg : ClosedGroup G) : IsCompact (operators (K G)) := by
  have eq : operators (K G) =
      closure (operators G) ∩ {A : V →L[ℝ] V | A† * A = 1} := by
    ext A
    rw [mem_K]
    constructor
    · exact fun h => ⟨subset_closure h.1,h.2⟩
    · rintro ⟨h,m⟩
      have d := congrArg ContinuousLinearMap.det (show A† * A = 1 from m)
      rw [det_mul,det_one] at d
      exact ⟨hg _ h (right_ne_zero_of_mul_eq_one d),m⟩
  apply (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset
  · rw [eq]
    exact isClosed_closure.inter (isClosed_eq (continuous_star.mul continuous_id) continuous_const)
  · intro A h
    rw [mem_closedBall,dist_zero_right]
    apply A.opNorm_le_bound zero_le_one
    intro x
    rw [orthogonal_norm (mem_K.mp h).2,one_mul]

theorem ClosedGroup.closed_K (hg : ClosedGroup G) : ClosedGroup (K G) :=
  fun _ h _ => hg.compact.isClosed.closure_subset h

theorem ClosedGroup.compact_principal (hg : ClosedGroup G) : IsCompact (principal (K G)) := by
  have : CompactSpace (operators (K G)) := isCompact_iff_compactSpace.mp hg.compact
  rw [principal,connectedComponentIn_eq_image (one_mem _)]
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

end QINilpotent.PaperII.MatrixGroup
