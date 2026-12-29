module

public import QINilpotent.PaperII.Orbit.Factors

/-! The compression of a horizontal operator. Linear dependence on the
operator is essential for passage from the local product to the component. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

noncomputable def compress (E F : Submodule ℝ V) : (V →L[ℝ] V) →ₗ[ℝ] (E →L[ℝ] F) where
  toFun A := F.orthogonalProjectionOnto.comp (A.comp E.subtypeL)
  map_add' A B := ContinuousLinearMap.ext fun x => map_add F.orthogonalProjectionOnto (A x) (B x)
  map_smul' t A := ContinuousLinearMap.ext fun x => map_smul F.orthogonalProjectionOnto t (A x)

theorem compress_apply (A : V →L[ℝ] V) (x : E) :
    compress E F A x = F.orthogonalProjectionOnto (A x.val) := rfl

theorem compress_inner (A : V →L[ℝ] V) (x : E) (y : F) :
    ⟪compress E F A x,y⟫ = ⟪A x.val,y.val⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y _

theorem compress_value (m : A ∈ preserving E) (x : E) :
    (compress E E A x).val = A x.val :=
  congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_,m _ x.property⟩ : E))

theorem compress_one (E : Submodule ℝ V) : compress E E 1 = 1 :=
  ContinuousLinearMap.ext (fun x => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)

theorem compress_zero (h : ∀ x ∈ E, A x ∈ Fᗮ) : compress E F A = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [compress_apply]
  change F.orthogonalProjectionOnto (A x.val) = 0
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact h _ x.property

theorem compress_adj (A : V →L[ℝ] V) (E F : Submodule ℝ V) :
    (compress E F A)† = compress F E (A†) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,compress_inner,
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm,compress_inner,real_inner_comm]

theorem compress_mul (A : V →L[ℝ] V) (b : B ∈ preserving E) :
    compress E E (A*B) = compress E E A * compress E E B := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = compress E E A (compress E E B x)
  rw [compress_apply,compress_apply A,compress_value b]
  rfl

theorem Highest.exp_fixed (h : Highest G D μ) (a : X ∈ raising G D) (b : x ∈ hSpace T μ) :
    NormedSpace.exp X x = x := by rw [exp_as_flow,h.fixed a b]

theorem Highest.lower_fixed (h : Highest G D μ) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (a : X ∈ lowering G D) (b : x ∈ hSpace T μ) :
    ((NormedSpace.exp X)†) x = x := by
  rw [exp_as_flow,adj_flow,h.fixed (t.adj_lowering hg p a) b]

end QINilpotent.PaperII.Orbit
