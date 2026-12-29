module

public import QINilpotent.PaperII.Roots.Torus
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! Joint weights are linear. We use simultaneous diagonalisation twice,
on the horizontal space and on its Lie algebra with the Frobenius product. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ρ : F →ₗ[ℝ] E →ₗ[ℝ] E} {μ ν : F →ₗ[ℝ] ℝ} {x y : E}

def weight (ρ : F →ₗ[ℝ] E →ₗ[ℝ] E) (μ : F →ₗ[ℝ] ℝ) : Submodule ℝ E :=
  ⨅ H, Module.End.eigenspace (ρ H) (μ H)

def weights (ρ : F →ₗ[ℝ] E →ₗ[ℝ] E) : Set (F →ₗ[ℝ] ℝ) := {μ | weight ρ μ ≠ ⊥}

theorem mem_weight : x ∈ weight ρ μ ↔ ∀ H, ρ H x = μ H • x := by
  simp only [weight,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]

theorem mem_weights : μ ∈ weights ρ ↔ ∃ x ∈ weight ρ μ, x ≠ 0 :=
  (weight ρ μ).ne_bot_iff

theorem weight_unique (h : x ∈ weight ρ μ) (k : x ∈ weight ρ ν) (a : x ≠ 0) : μ = ν := by
  ext H
  exact smul_left_injective ℝ a (((mem_weight.mp h) H).symm.trans (mem_weight.mp k H))

theorem weight_linear {χ : F → ℝ} (a : x ≠ 0) (h : ∀ H, ρ H x = χ H • x) :
    ∃ μ : F →ₗ[ℝ] ℝ, (μ : F → ℝ) = χ := by
  refine ⟨{ toFun := χ, map_add' := ?_, map_smul' := ?_ },rfl⟩
  · intro H K
    apply smul_left_injective ℝ a
    change χ (H+K) • x = (χ H + χ K) • x
    rw [← h,map_add,LinearMap.add_apply,h,h,add_smul]
  · intro t H
    apply smul_left_injective ℝ a
    change χ (t • H) • x = (t * χ H) • x
    rw [← h,map_smul,LinearMap.smul_apply,h,smul_smul]

theorem weight_span (h : (⨆ χ : F → ℝ, ⨅ H, Module.End.eigenspace (ρ H) (χ H)) = ⊤) :
    (⨆ μ, weight ρ μ) = ⊤ := by
  apply top_unique
  rw [← h]
  apply iSup_le
  intro χ x hx
  by_cases z : x = 0
  · rw [z]; exact Submodule.zero_mem _
  simp only [Submodule.mem_iInf,Module.End.mem_eigenspace_iff] at hx
  obtain ⟨μ,rfl⟩ := weight_linear z hx
  exact Submodule.mem_iSup_of_mem μ (mem_weight.mpr hx)

theorem weight_finite [FiniteDimensional ℝ E] (h : iSupIndep (weight ρ)) :
    (weights ρ).Finite :=
  Submodule.finite_ne_bot_of_iSupIndep h

theorem joint [FiniteDimensional ℝ E] (c : InnerProductSpace.Core ℝ E)
    (s : ∀ H x y, c.inner (ρ H x) y = c.inner x (ρ H y))
    (m : ∀ H K, Commute (ρ H) (ρ K)) :
    iSupIndep (weight ρ) ∧ (⨆ μ, weight ρ μ) = ⊤ := by
  let : NormedAddCommGroup E := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  have a : ∀ H, (ρ H).IsSymmetric := s
  refine ⟨?_,weight_span (LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute a
    (fun H K _ => m H K))⟩
  have b := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces a).independent
  exact b.comp (f := fun μ : F →ₗ[ℝ] ℝ => (μ : F → ℝ)) DFunLike.coe_injective

end QINilpotent.PaperII.Roots
