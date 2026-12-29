module

public import QINilpotent.PaperII.Orbit.Compression

/-! Compression to a highest space and vanishing of the cross terms.
The local identity is linear in the original operator after taking spans. -/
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

open NormedSpace

theorem near_compress (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) (v : Highest G D ν) :
    ∀ᶠ B in 𝓝 1, B ∈ operators G → ∃ Y ∈ rootSpace G T 0,
      compress (hSpace T μ) (hSpace T ν) B = compress (hSpace T μ) (hSpace T ν) (exp Y) := by
  filter_upwards [local_triangular t hg r] with B h
  intro b
  obtain ⟨X,x,Y,y,Z,z,rfl⟩ := h b
  refine ⟨Y,y,?_⟩
  apply ContinuousLinearMap.ext
  intro e
  apply ext_inner_right ℝ
  intro f
  rw [compress_inner,compress_inner]
  change ⟪exp X (exp Y (exp Z e.val)),f.val⟫ = _
  rw [u.exp_fixed z e.property,← ContinuousLinearMap.adjoint_inner_right,
    v.lower_fixed t hg p x f.property]

theorem cross_zero (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) (v : Highest G D ν) (d : μ ≠ ν)
    (a : A ∈ principal G) : compress (hSpace T μ) (hSpace T ν) A = 0 := by
  apply LinearMap.mem_ker.mp
  apply hg.linear _ a
  filter_upwards [near_compress t hg p r u v] with B h
  intro b
  obtain ⟨Y,y,e⟩ := h b
  rw [LinearMap.mem_ker,e]
  exact compress_zero (fun x z => t.orthogonal_spaces d (preserves_exp (preserves_neutral y) x z))

noncomputable def middleSpan (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V))
    (E : Submodule ℝ V) : Submodule ℝ (E →L[ℝ] E) :=
  Submodule.span ℝ ((fun X => compress E E (exp X)) '' (skewCentraliser G T : Set _))

theorem middle_exp (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (y : Y ∈ rootSpace G T 0) : compress (hSpace T μ) (hSpace T μ) (exp Y) ∈
      middleSpan G T (hSpace T μ) := by
  obtain ⟨H,Z,z,e⟩ := split_neutral t hg p y
  have m : exp Z ∈ preserving (hSpace T μ) := preserves_exp (preserves_neutral z.1)
  have f : compress (hSpace T μ) (hSpace T μ) (exp Y) =
      Real.exp (μ H) • compress (hSpace T μ) (hSpace T μ) (exp Z) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [e,compress_apply]
    change (hSpace T μ).orthogonalProjectionOnto (exp H.val (exp Z x.val)) =
      Real.exp (μ H) • (hSpace T μ).orthogonalProjectionOnto (exp Z x.val)
    rw [exp_as_flow H.val,flow_eigen (mem_hSpace.mp (m _ x.property) H),one_mul,map_smul]
  rw [f]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z,z,rfl⟩)

theorem red_compression (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) (u : Highest G D μ) (a : A ∈ principal G) :
    compress (hSpace T μ) (hSpace T μ) A ∈ middleSpan G T (hSpace T μ) := by
  apply hg.linear (T := (middleSpan G T (hSpace T μ)).comap (compress (hSpace T μ) (hSpace T μ))) _ a
  filter_upwards [near_compress t hg p r u u] with B h
  intro b
  obtain ⟨Y,y,e⟩ := h b
  rw [Submodule.mem_comap,e]
  exact middle_exp t hg p y

end QINilpotent.PaperII.Orbit
