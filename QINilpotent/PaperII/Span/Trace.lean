module

public import QINilpotent.PaperII.Span.Barycentre

/-! A non-zero symmetric direction in the derived algebra
has a positive horizontal weight. We need the trace only on the
whole horizontal space. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

omit [FiniteDimensional ℝ V] in
theorem derived_trace (h : X ∈ derived U) : tr X = 0 := by
  have t : derived U ≤ LinearMap.ker (tr (V := V)) := by
    apply derived_le
    intro P _ Q _
    rw [LinearMap.mem_ker,br_eq,map_sub,Roots.cyclic,sub_self]
  exact t h

theorem realised (t : Torus G T) (n : x ≠ 0) (k : H.val x = r • x) :
    ∃ ν ∈ hWeights T, ν H = r := by
  by_contra! h
  have e (y : V) : ⟪x,y⟫ = 0 := by
    induction y using t.weight_induction with
    | zero => rw [inner_zero_right]
    | add y z a b => rw [inner_add_right,a,b,add_zero]
    | mem ν y m =>
      by_cases z : y = 0
      · rw [z,inner_zero_right]
      have a := ContinuousLinearMap.adjoint_inner_right H.val x y
      rw [t.sym H.property,k,mem_hSpace.mp m H,real_inner_smul_left,real_inner_smul_right] at a
      exact (mul_eq_mul_right_iff.mp a).resolve_left (h ν (mem_weights.mpr ⟨_,m,z⟩))
  exact n (inner_self_eq_zero.mp (e x))

theorem positive_weight (t : Torus G T) (h : H.val ∈ derived (alg G)) (n : H.val ≠ 0) :
    ∃ ν ∈ hWeights T, 0 < ν H := by
  obtain ⟨b,v,e⟩ := symmetric_basis (t.sym H.property)
  have s (j) : H.val (b j) = v j • b j := by rw [e,Adapted.diagonal_apply]
  by_contra! h0
  have d (j) : v j ≤ 0 := by
    obtain ⟨ν,m,k⟩ := realised t (b.orthonormal.ne_zero j) (s j)
    rw [← k]
    exact h0 _ m
  have g : ∑ j, v j = 0 := by
    simpa only [tr_sum b,s,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one,
      one_pow,mul_one] using derived_trace h
  have z := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => d j)).mp g
  apply n
  apply ext_basis b
  intro j
  rw [s,z j (Finset.mem_univ _),zero_smul]
  rfl

def ScalarCentre (G : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∀ X ∈ centre (alg G) ⊓ symmetric V, ∃ r : ℝ, X = r • 1

omit [FiniteDimensional ℝ V] in
theorem scalar_value (h : H.val = r • 1) (u : ν ∈ hWeights T) : ν H = r := by
  obtain ⟨x,m,n⟩ := mem_weights.mp u
  apply smul_left_injective ℝ n
  change ν H • x = r • x
  rw [← mem_hSpace.mp m H,h]
  rfl

theorem positive_face (c : Chamber G D) (s : ScalarCentre G) (f : Exposes H r S)
    (a : μ ∈ S) (b : ν ∈ hWeights T) (n : ν ∉ S) :
    ∃ Z : T, Z.val ∈ derived (alg G) ∧ ∀ α ∈ S, 0 < α Z := by
  obtain ⟨A,u,B,v,e⟩ := Submodule.mem_sup.mp ((c.torus.split c.closed c.polar).ge H.property)
  let Y : T := ⟨A,c.torus.central c.closed c.polar u⟩
  let Z : T := ⟨B,v.1⟩
  have eq : H = Y + Z := (Subtype.ext e).symm
  obtain ⟨k,hk⟩ := s A u
  have val (α : T →ₗ[ℝ] ℝ) (w : α ∈ hWeights T) : α H = k + α Z := by
    rw [eq,map_add,scalar_value (H := Y) hk w]
  have nz : Z.val ≠ 0 := by
    intro z
    have d : Z = 0 := Subtype.ext z
    apply n
    apply (f.on_face ν b).mpr
    rw [← (f.on_face μ (f.subset a)).mp a,val ν b,val μ (f.subset a),d,map_zero,map_zero]
  obtain ⟨β,m,pos⟩ := positive_weight c.torus (H := Z) v.2 nz
  refine ⟨Z,v.2,fun α w => ?_⟩
  have h := f.bound β m
  rw [← (f.on_face α (f.subset w)).mp w,val β m,val α (f.subset w)] at h
  exact pos.trans_le (le_of_add_le_add_left h)

end QINilpotent.PaperII.Span
