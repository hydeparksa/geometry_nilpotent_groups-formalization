module

public import QINilpotent.PaperII.Roots.Spaces

/-! Direct sum of the joint eigenspaces of the adjoint action. To
apply simultaneous diagonalisation we use the Frobenius product only on
the underlying real vector space of the algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

@[instance_reducible] noncomputable def frobCore (T : Submodule ℝ (V →L[ℝ] V)) : InnerProductSpace.Core ℝ T where
  inner X Y := frob X.val Y.val
  conj_inner_symm X Y := frob_symm Y.val X.val
  re_inner_nonneg X := frob_nonneg X.val
  add_left X Y Z := by
    change frob (X.val + Y.val) Z.val = _
    rw [map_add,LinearMap.add_apply]
  smul_left X Y r := by
    change frob (r • X.val) Y.val = r * frob X.val Y.val
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite X h := Subtype.ext (frob_zero h)

noncomputable def Torus.action (t : Torus G T) (hg : ClosedGroup G) :
    T →ₗ[ℝ] alg G →ₗ[ℝ] alg G :=
  LinearMap.mk₂ ℝ (fun H X => ⟨br H.val X.val,hg.bracket (t.le H.property) X.property⟩)
    (fun H D X => Subtype.ext (by
      change br (H.val + D.val) X.val = _
      rw [map_add,LinearMap.add_apply]; rfl))
    (fun r H X => Subtype.ext (by
      change br (r • H.val) X.val = _
      rw [map_smul,LinearMap.smul_apply]; rfl))
    (fun H X Y => Subtype.ext (map_add (br H.val) X.val Y.val))
    (fun r H X => Subtype.ext (map_smul (br H.val) r X.val))

theorem Torus.adjoint (t : Torus G T) (hg : ClosedGroup G) :
    iSupIndep (weight (t.action hg)) ∧ (⨆ μ, weight (t.action hg) μ) = ⊤ := by
  apply joint (frobCore (alg G))
  · intro H X Y
    change frob (br H.val X.val) Y.val = frob X.val (br H.val Y.val)
    rw [frob_br,t.sym H.property]
  · intro H D
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change br H.val (br D.val X.val) = br D.val (br H.val X.val)
    rw [br_jacobi,t.comm H.property D.property,map_zero,LinearMap.zero_apply,zero_add]

theorem Torus.root_eq (t : Torus G T) (hg : ClosedGroup G) (α : T →ₗ[ℝ] ℝ) :
    rootSpace G T α = (weight (t.action hg) α).map (alg G).subtype := by
  ext X
  constructor
  · intro h
    exact ⟨⟨X,h.1⟩,mem_weight.mpr fun H => Subtype.ext (h.2 H),rfl⟩
  · rintro ⟨X,x,rfl⟩
    exact ⟨X.property,fun H => congrArg Subtype.val (mem_weight.mp x H)⟩

theorem Torus.root_sum (t : Torus G T) (hg : ClosedGroup G) :
    (⨆ α, rootSpace G T α) = alg G := by
  simp_rw [t.root_eq hg]
  rw [← Submodule.map_iSup,(t.adjoint hg).2,Submodule.map_top,Submodule.range_subtype]

theorem Torus.finite_adjoint (t : Torus G T) (hg : ClosedGroup G) : (adjointWeights G T).Finite := by
  refine (weight_finite (t.adjoint hg).1).subset ?_
  intro α h e
  apply h
  rw [t.root_eq hg,e,Submodule.map_bot]

theorem Torus.root_induction (t : Torus G T) (hg : ClosedGroup G)
    {motive : (V →L[ℝ] V) → Prop} (x : X ∈ alg G)
    (mem : ∀ α Y, Y ∈ rootSpace G T α → motive Y)
    (zero : motive 0) (add : ∀ Y Z, motive Y → motive Z → motive (Y+Z)) : motive X := by
  rw [← t.root_sum hg] at x
  exact Submodule.iSup_induction _ (motive := motive) x mem zero add

end QINilpotent.PaperII.Roots
