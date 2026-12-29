module

public import QINilpotent.PaperII.Roots.Normaliser

/-! Transport of roots and weights by the compact normaliser. All
maps act on the full weight spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

namespace Normalises

noncomputable def twist (h : Normalises G T A) (μ : T →ₗ[ℝ] ℝ) : T →ₗ[ℝ] ℝ :=
  μ.comp h.onT.symm.toLinearMap

theorem twist_onT (h : Normalises G T A) (μ : T →ₗ[ℝ] ℝ) (H : T) : h.twist μ (h.onT H) = μ H :=
  congrArg μ (h.onT.symm_apply_apply H)

theorem adj_twist (h : Normalises G T A) (μ : T →ₗ[ℝ] ℝ) (H : T) :
    h.adjoint.twist μ H = μ (h.onT H) := by
  apply congrArg μ
  apply Subtype.ext
  change rot ((A†)†) H.val = rot A H.val
  rw [ContinuousLinearMap.adjoint_adjoint]

theorem cancel_twist (h : Normalises G T A) (μ : T →ₗ[ℝ] ℝ) :
    h.adjoint.twist (h.twist μ) = μ := by
  ext H
  rw [h.adj_twist,h.twist_onT]

theorem twist_ne (h : Normalises G T A) (d : μ ≠ 0) : h.twist μ ≠ 0 := by
  intro e
  apply d
  ext H
  rw [← h.twist_onT μ H,e,LinearMap.zero_apply,LinearMap.zero_apply]

theorem root (h : Normalises G T A) (hg : ClosedGroup G) (a : X ∈ rootSpace G T α) :
    rot A X ∈ rootSpace G T (h.twist α) := by
  refine ⟨rot_alg hg h.orthogonal a.1,fun H => ?_⟩
  obtain ⟨H,rfl⟩ := h.onT.surjective H
  rw [onT_eq,← rot_br h.orthogonal,a.2 H,map_smul,twist_onT]

theorem permutes (h : Normalises G T A) (hg : ClosedGroup G) (a : α ∈ roots G T) :
    h.twist α ∈ roots G T := by
  obtain ⟨X,x,n⟩ := mem_adjointWeights.mp a.1
  refine ⟨mem_adjointWeights.mpr ⟨_,h.root hg x,?_⟩,h.twist_ne a.2⟩
  exact fun e => n (rot_injective h.orthogonal (e.trans (map_zero _).symm))

theorem regular (h : Normalises G T A) (hg : ClosedGroup G) (r : Regular G D) :
    Regular G (h.onT D) := by
  intro α a
  rw [← h.adj_twist α D]
  exact r _ (h.adjoint.permutes hg a)

theorem horizontal (h : Normalises G T A) (a : x ∈ hSpace T μ) : A x ∈ hSpace T (h.twist μ) := by
  apply mem_hSpace.mpr
  intro H
  obtain ⟨H,rfl⟩ := h.onT.surjective H
  rw [onT_eq,rot_apply h.orthogonal,mem_hSpace.mp a H,map_smul,twist_onT]

theorem space (h : Normalises G T A) (μ : T →ₗ[ℝ] ℝ) :
    (hSpace T μ).map A.toLinearMap = hSpace T (h.twist μ) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h.horizontal hx
  · intro y hy
    have e := h.adjoint.horizontal hy
    rw [cancel_twist] at e
    refine ⟨_,e,?_⟩
    change (A * A†) y = y
    rw [K_mul_adj h.orthogonal]
    rfl

end Normalises

end QINilpotent.PaperII.Roots
