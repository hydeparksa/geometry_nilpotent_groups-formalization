module

public import QINilpotent.PaperII.Coercivity.Control

/-! The normal subgroup condition is used at just one point.
It makes the norm on every translate of the chosen vector a single
linear coefficient of the same representation. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}

structure NormalBetween (G M : Subgroup (V ≃ₗ[ℝ] V)) : Prop extends Intermediate G M where
  normal : ∀ a ∈ G, ∀ b ∈ M, a⁻¹*b*a ∈ M

theorem NormalBetween.self (G : Subgroup (V ≃ₗ[ℝ] V)) : NormalBetween G G :=
  ⟨.self G,fun _ a _ b => G.mul_mem (G.mul_mem (G.inv_mem a) b) a⟩

theorem NormalBetween.conj (i : NormalBetween G H) (k : A ∈ operators (K G))
    (m : B ∈ operators H) : A† * B * A ∈ operators H := by
  obtain ⟨a,ma,rfl⟩ := k
  obtain ⟨b,mb,rfl⟩ := m
  rw [ma.2,← op_mul,← op_mul]
  exact mem_operators.mpr (i.normal _ ma.1 _ mb)

variable {ℓ : Dual ℝ W}

theorem norm_coefficient (h : Witness ρ H v ℓ) (i : NormalBetween G H)
    (w : W) (m : w ∈ compactOrbit ρ G v) :
    ∃ f : Dual ℝ W, ∀ A ∈ operators H, f (ρ.act A w) = ‖ρ.act A w‖ - ⟪w,ρ.act A w⟫ := by
  obtain ⟨k,u,rfl⟩ := m
  refine ⟨ℓ.comp (ρ.act (k†)).toLinearMap - (innerSL ℝ (ρ.act k v)).toLinearMap,?_⟩
  intro A a
  have b : A ∈ operators G := Set.image_mono i.upper a
  have d := h.coefficient (i.conj u a)
  rw [ρ.product (operators_mul (mem_K.mp (adj_K u)).1 b) (mem_K.mp u).1,
    ρ.product (mem_K.mp (adj_K u)).1 b,ρ.norm (adj_K u)] at d
  exact congrArg (· - ⟪ρ.act k v,ρ.act A (ρ.act k v)⟫) d

theorem bounded (ρ : Rep G W) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : V →L[ℝ] V, ‖A‖ ≤ m → ‖ρ.act A‖ ≤ C := by
  obtain ⟨r,h⟩ := (isCompact_closedBall (0 : V →L[ℝ] V) m).exists_bound_of_continuousOn ρ.cont.continuousOn
  exact ⟨max r 0,le_max_right _ _,fun A a =>
    (h _ (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_max_left _ _)⟩

omit [FiniteDimensional ℝ W] in
theorem off_bound (w : W) (u : ‖w‖ = 1) (S : W →L[ℝ] W)
    {C : ℝ} (a : ‖S‖ ≤ C) :
    ‖off w S‖^2 ≤ 2*C * (‖S w‖ - ⟪w,S w⟫) := by
  have b : ⟪w,S w⟫ ≤ ‖S w‖ :=
    (Real.le_norm_self _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [u,one_mul]))
  have c := S.le_opNorm w
  rw [u,mul_one] at c
  apply le_trans (b := 2*‖S w‖ * (‖S w‖ - ⟪w,S w⟫))
  · rw [off_apply,norm_sub_sq_real,real_inner_smul_right,real_inner_comm w (S w),
      norm_smul,u,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (‖S w‖ - ⟪w,S w⟫)]
  · exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr b)

end QINilpotent.PaperII.Coercivity
