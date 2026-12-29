module

public import QINilpotent.PaperII.AuditRank.Coordinates
public import QINilpotent.PaperII.AuditManifold.Stratification

/-! A non-zero complex vector in the first layer has two independent adjoint images as soon as the real second layer detects that first vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Rank
open Module Set LieAlgebra
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {P Q : Submodule ℝ L} {x : ℂ ⊗[ℝ] L}

theorem detects {R : Submodule ℝ L} (h : x ∈ P.baseChange ℂ) (nz : x ≠ 0)
    (test : ∀ v ∈ P, (∀ y ∈ Q, ⁅v,y⁆ = 0) → v = 0)
    (rise : ∀ v ∈ P, ∀ y ∈ Q, ⁅v,y⁆ ∈ R) :
    ∃ z ∈ LinearMap.range (ad ℂ _ x), z ∈ R.baseChange ℂ ∧ z ≠ 0 := by
  have move : ∃ y ∈ Q, ⁅x,(1:ℂ) ⊗ₜ[ℝ] y⁆ ≠ 0 := by
    by_contra! na
    have z (p : ℂ →ₗ[ℝ] ℝ) : part p x = 0 := by
      apply test _ (part_mem h p)
      intro y hy
      rw [← part_bracket,na y hy,map_zero]
    apply nz
    simpa only [z,TensorProduct.tmul_zero,add_zero] using (separate x).symm
  obtain ⟨y,hy,b⟩ := move
  have m (p : ℂ →ₗ[ℝ] ℝ) : part p ⁅x,(1:ℂ) ⊗ₜ[ℝ] y⁆ ∈ R := by
    rw [part_bracket]
    exact rise _ (part_mem h p) y hy
  refine ⟨_,⟨_,ad_apply ℂ _ x ((1:ℂ) ⊗ₜ[ℝ] y)⟩,?_,b⟩
  rw [← separate ⁅x,(1:ℂ) ⊗ₜ[ℝ] y⁆]
  exact Submodule.add_mem _ (R.tmul_mem_baseChange_of_mem _ (m _))
    (R.tmul_mem_baseChange_of_mem _ (m _))

theorem two [FiniteDimensional ℝ L] {U : Submodule ℂ (ℂ ⊗[ℝ] L)}
    (d : Disjoint P Q)
    (f : ∃ z ∈ U, z ∈ P.baseChange ℂ ∧ z ≠ 0)
    (s : ∃ z ∈ U, z ∈ Q.baseChange ℂ ∧ z ≠ 0) : 2 ≤ finrank ℂ U := by
  obtain ⟨v,hv,mv,nv⟩ := f
  obtain ⟨w,hw,mw,nw⟩ := s
  have li : LinearIndependent ℂ ![v,w] := by
    refine linearIndependent_fin2.mpr ⟨nw,fun a eq => ?_⟩
    change a • w = v at eq
    exact nv (Submodule.disjoint_def.mp (disjoint d) _ mv (eq ▸ (Q.baseChange ℂ).smul_mem a mw))
  have sub : Submodule.span ℂ (range ![v,w]) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact hv
    · exact hw
  simpa only [finrank_span_eq_card li,Fintype.card_fin] using Submodule.finrank_mono sub

end QINilpotent.PaperII.Audit.Rank
