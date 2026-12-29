module

public import QINilpotent.PaperII.MatrixGroup.Linear

/-! Adjoints and commutators in the infinitesimal action. Conjugation
by an exponential will also be used for the variations on the compact group. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

noncomputable def br : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
  LinearMap.mul ℝ _ - (LinearMap.mul ℝ _).flip

omit [FiniteDimensional ℝ V] in
theorem br_eq (X Y : V →L[ℝ] V) : br X Y = X * Y - Y * X := rfl

omit [FiniteDimensional ℝ V] in
theorem br_skew (X Y : V →L[ℝ] V) : br X Y = -br Y X := (neg_sub _ _).symm

omit [FiniteDimensional ℝ V] in
theorem br_jacobi (X Y Z : V →L[ℝ] V) :
    br X (br Y Z) = br (br X Y) Z + br Y (br X Z) := by
  simp only [br_eq,mul_sub,sub_mul,mul_assoc]
  abel

omit [FiniteDimensional ℝ V] in
theorem br_prod (X Y Z : V →L[ℝ] V) :
    br X (Y*Z) = br X Y * Z + Y * br X Z := by
  simp only [br_eq,mul_sub,sub_mul,mul_assoc]
  abel

theorem br_adj (X Y : V →L[ℝ] V) : (br X Y)† = br (Y†) (X†) := by
  rw [br_eq,map_sub,adj_mul,adj_mul,br_eq]

theorem adj_flow (X : V →L[ℝ] V) (t : ℝ) : (flow X t)† = flow (X†) t := by
  rw [flow,← ContinuousLinearMap.star_eq_adjoint,NormedSpace.star_exp,
    ContinuousLinearMap.star_eq_adjoint,adj_smul]
  rfl

theorem adj_mem (p : PolarGroup G) (h : A ∈ operators G) : A† ∈ operators G := by
  obtain ⟨a,ha,rfl⟩ := h
  exact p.transpose ha

theorem adj_principal (p : PolarGroup G) (h : A ∈ principal G) : A† ∈ principal G := by
  have t := principal_map (continuous_star : Continuous (star : (V →L[ℝ] V) → _))
    (fun _ => adj_mem p) h
  rw [star_one] at t
  exact t

theorem adj_alg (hg : ClosedGroup G) (p : PolarGroup G) (h : X ∈ alg G) : X† ∈ alg G :=
  mem_alg (fun t => by rw [← adj_flow]; exact adj_mem p (hg.line h t))

theorem ClosedGroup.conj (hg : ClosedGroup G) (a : A ∈ operators G) (b : B ∈ operators G)
    (e : A * B = 1) (h : X ∈ alg G) : A * X * B ∈ alg G := by
  have d := ((flow_deriv_zero X).const_mul A).mul_const B
  exact hg.tangent (.of_forall fun t => operators_mul (operators_mul a (hg.line h t)) b)
    (by simp only [flow_unit,mul_one,e]) d

noncomputable def turn (X A : V →L[ℝ] V) (s : ℝ) := flow X s * A * flow X (-s)

omit [FiniteDimensional ℝ V] in
theorem turn_zero (X A : V →L[ℝ] V) : turn X A 0 = A := by
  rw [turn,neg_zero,flow_unit,one_mul,mul_one]

theorem turn_deriv (X A : V →L[ℝ] V) (s : ℝ) :
    HasDerivAt (turn X A) (br X (turn X A s)) s := by
  have h := ((flow_deriv X s).mul_const A).mul (flow_reverse X s)
  change HasDerivAt (turn X A) (X * flow X s * A * flow X (-s) +
    flow X s * A * -(flow X (-s) * X)) s at h
  simpa only [br_eq,turn,mul_neg,sub_eq_add_neg,mul_assoc] using h

theorem ClosedGroup.bracket (hg : ClosedGroup G) (h : X ∈ alg G) (k : Y ∈ alg G) :
    br X Y ∈ alg G := by
  have d := turn_deriv X Y 0
  rw [turn_zero] at d
  exact deriv_mem d (.of_forall fun s => hg.conj (hg.line h s) (hg.line h (-s)) (flow_pair X s) k)

end QINilpotent.PaperII.MatrixGroup
