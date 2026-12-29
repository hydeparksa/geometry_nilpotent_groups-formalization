module

public import QINilpotent.PaperII.MatrixGroup.Compact

/-! Skew directions and the polar factorisation inside the horizontal group. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

theorem ClosedGroup.skew_line (hg : ClosedGroup G) (h : X ∈ alg G) (s : X† = -X) (t : ℝ) :
    flow X t ∈ operators (K G) := by
  refine mem_K.mpr ⟨hg.line h t,?_⟩
  rw [adj_flow,s,show flow (-X) t = flow X (-t) by rw [flow,flow,smul_neg,neg_smul],
    ← flow_add,neg_add_cancel,flow_unit]

theorem ClosedGroup.skew_iff (hg : ClosedGroup G) : X ∈ alg (K G) ↔ X ∈ alg G ∧ X† = -X := by
  constructor
  · intro h
    have e : flow (X†) = flow (-X) := by
      funext t
      have a := (mem_K.mp (hg.closed_K.line h t)).2
      have b := congrArg (· * flow X (-t)) a
      rw [mul_assoc,flow_pair,mul_one,one_mul,adj_flow] at b
      rw [b,flow,flow,smul_neg,neg_smul]
    refine ⟨mem_alg fun t => (mem_K.mp (hg.closed_K.line h t)).1,?_⟩
    have d := flow_deriv_zero (X†)
    rw [e] at d
    exact d.unique (flow_deriv_zero (-X))
  · exact fun h => mem_alg (hg.skew_line h.1 h.2)

theorem ClosedGroup.skew_principal (hg : ClosedGroup G) (h : X ∈ alg G) (s : X† = -X)
    (t : ℝ) : flow X t ∈ principal (K G) := flow_connected (hg.skew_line h s) t

theorem polar_right (p : PolarGroup G) (h : A ∈ operators G) :
    ∃ B ∈ operators (K G), ∃ X ∈ alg G, X† = X ∧ A = B * flow X (1/2) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨X,s,e,m⟩ := p _ ha
  refine ⟨operator a * flow X (-(1/2)),?_,X,mem_alg m,s,?_⟩
  · refine mem_K.mpr ⟨operators_mul (mem_operators.mpr ha) (m _),?_⟩
    rw [adj_mul,adj_flow,s,mul_assoc,← mul_assoc ((operator a)†),← e,
      ← flow_add,← flow_add,show -(1/2 : ℝ) + (1 + -(1/2)) = 0 by norm_num,flow_unit]
  · rw [mul_assoc,← flow_add,neg_add_cancel,flow_unit,mul_one]

theorem polar_left (p : PolarGroup G) (h : A ∈ operators G) :
    ∃ B ∈ operators (K G), ∃ X ∈ alg G, X† = X ∧ A = flow X (1/2) * B := by
  obtain ⟨B,hB,X,hX,s,e⟩ := polar_right p (adj_mem p h)
  exact ⟨B†,adj_K hB,X,hX,s,by
    rw [← ContinuousLinearMap.adjoint_adjoint A,e,adj_mul,adj_flow,s]⟩

theorem ClosedGroup.factor (hg : ClosedGroup G) (p : PolarGroup G) (h : A ∈ operators G) :
    ∃ B ∈ principal G, ∃ C ∈ operators (K G), A = B * C := by
  obtain ⟨C,hC,X,hX,_,e⟩ := polar_left p h
  exact ⟨_,hg.line_principal hX _,C,hC,e⟩

end QINilpotent.PaperII.MatrixGroup
