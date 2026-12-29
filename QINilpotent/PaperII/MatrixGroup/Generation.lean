module

public import QINilpotent.PaperII.MatrixGroup.Principal

/-! Pass from local information to the identity component. The induction
principle only uses multiplication by the exponentials of tangent vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

theorem connected_propagation {E : Type*} [TopologicalSpace E] {S : Set E} {C : E → Prop}
    (h : IsPreconnected S) (step : ∀ a ∈ S, ∀ᶠ b in 𝓝 a, b ∈ S → (C b ↔ C a))
    {a : E} (ha : a ∈ S) (ca : C a) : ∀ b ∈ S, C b := by
  let U := interior {b | b ∈ S → C b}
  let W := interior {b | b ∈ S → ¬ C b}
  have u (x) (hx : x ∈ S) (cx : C x) : x ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [step x hx] with y hy using fun h => (hy h).mpr cx
  have w (x) (hx : x ∈ S) (cx : ¬ C x) : x ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [step x hx] with y hy using fun h c => cx ((hy h).mp c)
  have s : S ⊆ U ∪ W := fun x hx => (em (C x)).imp (u x hx) (w x hx)
  intro b hb
  by_contra cb
  obtain ⟨x,hx,hu,hw⟩ := h U W isOpen_interior isOpen_interior s
    ⟨a,ha,u a ha ca⟩ ⟨b,hb,w b hb cb⟩
  exact interior_subset hw hx (interior_subset hu hx)

theorem ClosedGroup.local_right (hg : ClosedGroup G) (h : A ∈ operators G) :
    ∀ᶠ B in 𝓝 A, B ∈ operators G → ∃ X ∈ alg G, A * NormedSpace.exp X = B := by
  obtain ⟨a,ha,rfl⟩ := h
  have t := (continuous_id.const_mul (operator a⁻¹)).tendsto (operator a)
  simp only [id_eq,inv_op] at t
  filter_upwards [t.eventually hg.near_exp] with B hB
  intro b
  obtain ⟨X,hX,e⟩ := hB (operators_mul (mem_operators.mpr (G.inv_mem ha)) b)
  exact ⟨X,hX,by rw [e,← mul_assoc,op_inv,one_mul]⟩

theorem ClosedGroup.generate (hg : ClosedGroup G) {P : (V →L[ℝ] V) → Prop}
    (p : P 1) (step : ∀ A ∈ principal G, P A → ∀ X ∈ alg G, ∀ t, P (A * flow X t))
    (h : A ∈ principal G) : P A := by
  refine connected_propagation isPreconnected_connectedComponentIn ?_ (principal_one G) p _ h
  intro B hB
  filter_upwards [hg.local_right (principal_sub G hB)] with C hC
  intro c
  obtain ⟨X,hX,rfl⟩ := hC (principal_sub G c)
  constructor
  · intro pc
    have a := step _ c pc X hX (-1)
    rw [mul_assoc,show NormedSpace.exp X = flow X 1 from by rw [flow,one_smul],
      flow_pair,mul_one] at a
    exact a
  · intro pb
    simpa only [flow,one_smul] using step _ hB pb X hX 1

theorem ClosedGroup.near_principal (hg : ClosedGroup G) (h : A ∈ principal G) :
    ∀ᶠ B in 𝓝 A, B ∈ operators G → B ∈ principal G := by
  filter_upwards [hg.local_right (principal_sub G h)] with B k
  intro b
  obtain ⟨X,hX,rfl⟩ := k b
  exact principal_mul h (hg.exp_principal hX)

end QINilpotent.PaperII.MatrixGroup
