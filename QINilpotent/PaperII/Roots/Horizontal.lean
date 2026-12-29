module

public import QINilpotent.PaperII.Roots.Generic

/-! The horizontal weight spaces. Different weights give orthogonal
spaces, including in the presence of multiplicities. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

noncomputable def standardAction (T : Submodule ℝ (V →L[ℝ] V)) : T →ₗ[ℝ] V →ₗ[ℝ] V :=
  (ContinuousLinearMap.coeLM ℝ).comp T.subtype

noncomputable abbrev hSpace (T : Submodule ℝ (V →L[ℝ] V)) (μ : T →ₗ[ℝ] ℝ) :=
  weight (standardAction T) μ

noncomputable abbrev hWeights (T : Submodule ℝ (V →L[ℝ] V)) := weights (standardAction T)

omit [FiniteDimensional ℝ V] in
theorem mem_hSpace : x ∈ hSpace T μ ↔ ∀ H : T, H.val x = μ H • x := mem_weight

theorem Commuting.horizontal (t : Commuting G T) :
    iSupIndep (hSpace T) ∧ (⨆ μ, hSpace T μ) = ⊤ := by
  apply joint (InnerProductSpace.toCore (𝕜 := ℝ))
  · intro H x y
    change ⟪H.val x,y⟫ = ⟪x,H.val y⟫
    rw [← ContinuousLinearMap.adjoint_inner_right,t.sym H.property]
  · intro H D
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (sub_eq_zero.mp (show H.val * D.val - D.val * H.val = 0 from
      t.comm H.property D.property)) x

theorem Commuting.finite_horizontal (t : Commuting G T) : (hWeights T).Finite :=
  weight_finite t.horizontal.1

theorem Commuting.weight_induction (t : Commuting G T) {motive : V → Prop} (x : V)
    (mem : ∀ μ y, y ∈ hSpace T μ → motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x := by
  have hx : x ∈ ⨆ μ, hSpace T μ := by rw [t.horizontal.2]; exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := motive) hx mem zero add

theorem Commuting.orthogonal (t : Commuting G T) (h : μ ≠ ν) (a : x ∈ hSpace T μ) (b : y ∈ hSpace T ν) :
    ⟪x,y⟫ = 0 := by
  obtain ⟨H,d⟩ := DFunLike.ne_iff.mp h
  have e := ContinuousLinearMap.adjoint_inner_right H.val x y
  rw [t.sym H.property,mem_hSpace.mp a H,mem_hSpace.mp b H,real_inner_smul_left,
    real_inner_smul_right] at e
  exact (mul_eq_mul_right_iff.mp e.symm).resolve_left d

theorem Commuting.orthogonal_spaces (t : Commuting G T) (h : μ ≠ ν) :
    hSpace T μ ≤ (hSpace T ν)ᗮ := by
  intro x a
  exact fun y b => t.orthogonal h.symm b a

end QINilpotent.PaperII.Roots
