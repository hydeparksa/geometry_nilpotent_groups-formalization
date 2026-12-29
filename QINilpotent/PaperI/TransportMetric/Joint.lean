module

public import QINilpotent.PaperI.TransportForms.Section
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! Simultaneous orthonormal diagonalisation. Choose an orthonormal basis in each joint eigenspace and then reindex their union. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

theorem joint_basis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ι → Module.End ℝ E}
    (hs : ∀ i, (A i).IsSymmetric) (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ E), Orthonormal ℝ b ∧
      ∀ i j, ∃ r : ℝ, A i (b j) = r • b j := by
  classical
  let W := fun χ : ι → ℝ => ⨅ i, Module.End.eigenspace (A i) (χ i)
  let b := fun χ => stdOrthonormalBasis ℝ (W χ)
  let σ := Σ χ, Fin (finrank ℝ (W χ))
  let v := fun j : σ => (b j.1 j.2).val
  have orth : Orthonormal ℝ v :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs).orthonormal_sigma_orthonormal
      (fun χ => (b χ).orthonormal)
  have gen : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have sup : ⨆ χ, W χ = ⊤ :=
      LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs (fun i j _ => hc i j)
    rw [← sup]
    apply iSup_le
    intro χ
    have eq : Submodule.span ℝ (Set.range ((W χ).subtype ∘ (b χ).toBasis)) = W χ := by
      rw [Set.range_comp,Submodule.span_image,Basis.span_eq,Submodule.map_subtype_top]
    exact eq.ge.trans (Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨⟨χ,j⟩,rfl⟩))
  let _ : Finite σ := orth.linearIndependent.finite
  let _ := Fintype.ofFinite σ
  let f := Fintype.equivFin σ
  refine ⟨_,(Basis.mk orth.linearIndependent gen).reindex f,?_,?_⟩
  · simpa only [Function.comp_def,Basis.reindex_apply,Basis.mk_apply,
      Basis.coe_reindex,Basis.coe_mk] using orth.comp f.symm f.symm.injective
  intro i j
  rw [Basis.reindex_apply,Basis.mk_apply]
  have hv : v (f.symm j) ∈ W (f.symm j).1 := (b _ _).property
  simp only [W,Submodule.mem_iInf,Module.End.mem_eigenspace_iff] at hv
  exact ⟨_,hv i⟩

end QINilpotent.PaperI.Transport
