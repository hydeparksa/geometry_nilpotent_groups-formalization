module

public import QINilpotent.PaperII.MatrixGroup.Parametrise

/-! The identity component viewed either in the algebra of operators
or as a subgroup. All translations are taken in the ambient operator space. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

noncomputable def principal (G : Subgroup (V ≃ₗ[ℝ] V)) : Set (V →L[ℝ] V) :=
  connectedComponentIn (operators G) 1

theorem principal_sub (G : Subgroup (V ≃ₗ[ℝ] V)) : principal G ⊆ operators G :=
  connectedComponentIn_subset _ _

theorem principal_one (G : Subgroup (V ≃ₗ[ℝ] V)) : 1 ∈ principal G :=
  mem_connectedComponentIn (one_mem G)

theorem principal_mono {H : Subgroup (V ≃ₗ[ℝ] V)} (h : G ≤ H) : principal G ⊆ principal H :=
  connectedComponentIn_mono _ (Set.image_mono h)

theorem ClosedGroup.line_principal (hg : ClosedGroup G) (h : X ∈ alg G) (t : ℝ) :
    flow X t ∈ principal G := flow_connected (hg.line h) t

theorem ClosedGroup.exp_principal (hg : ClosedGroup G) (h : X ∈ alg G) :
    NormedSpace.exp X ∈ principal G := by simpa only [flow,one_smul] using hg.line_principal h 1

theorem principal_map {f : (V →L[ℝ] V) → V →L[ℝ] V} (cf : Continuous f)
    (m : MapsTo f (operators G) (operators G)) (h : A ∈ principal G) :
    f A ∈ connectedComponentIn (operators G) (f 1) :=
  (isPreconnected_connectedComponentIn.image f cf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (principal_one G))
    (show f '' (principal G) ⊆ operators G from by
      rintro _ ⟨B,hB,rfl⟩
      exact m (principal_sub G hB)) (mem_image_of_mem f h)

theorem principal_mul (h : A ∈ principal G) (k : B ∈ principal G) : A*B ∈ principal G := by
  have t := principal_map (continuous_id.const_mul A)
    (fun _ => operators_mul (principal_sub G h)) k
  change A * B ∈ connectedComponentIn _ (A * 1) at t
  rwa [mul_one,← connectedComponentIn_eq h] at t

theorem principal_inv (h : operator a ∈ principal G) : operator a⁻¹ ∈ principal G := by
  have m := mem_operators.mp (principal_sub G h)
  have t := principal_map (continuous_id.const_mul (operator a⁻¹))
    (fun _ => operators_mul (mem_operators.mpr (G.inv_mem m))) h
  change operator a⁻¹ * operator a ∈ connectedComponentIn _ (operator a⁻¹ * 1) at t
  rw [inv_op,mul_one] at t
  unfold principal
  rw [← connectedComponentIn_eq t]
  exact mem_connectedComponentIn (mem_operators.mpr (G.inv_mem m))

theorem principal_conjugate (h : a ∈ G) (k : B ∈ principal G) :
    operator a * B * operator a⁻¹ ∈ principal G := by
  have t := principal_map ((continuous_id.const_mul (operator a)).mul_const (operator a⁻¹))
    (fun _ hb => operators_mul (operators_mul (mem_operators.mpr h) hb)
      (mem_operators.mpr (G.inv_mem h))) k
  change _ ∈ connectedComponentIn _ (operator a * 1 * operator a⁻¹) at t
  rwa [mul_one,op_inv] at t

noncomputable def component (G : Subgroup (V ≃ₗ[ℝ] V)) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {a | operator a ∈ principal G}
  mul_mem' := principal_mul
  one_mem' := principal_one G
  inv_mem' := principal_inv

theorem component_le (G : Subgroup (V ≃ₗ[ℝ] V)) : component G ≤ G :=
  fun _ h => mem_operators.mp (principal_sub _ h)

theorem operators_component (G : Subgroup (V ≃ₗ[ℝ] V)) : operators (component G) = principal G := by
  ext A
  constructor
  · rintro ⟨a,h,rfl⟩
    exact h
  · intro h
    obtain ⟨a,_,rfl⟩ := principal_sub G h
    exact ⟨a,h,rfl⟩

end QINilpotent.PaperII.MatrixGroup
