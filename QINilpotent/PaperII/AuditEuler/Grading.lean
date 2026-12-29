module

public import QINilpotent.PaperII.AuditEuler.Complex

/-! Graded dilations on the direct sum preserve brackets and commute with the action. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}
    (h : Positive B W A)

omit [FiniteDimensional ℝ L] in
include h in
theorem induction {motive : L → Prop} (x : L)
    (mem : ∀ j y, y ∈ W j → motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x := by
  apply Submodule.iSup_induction W (motive := motive) _ mem zero add
  exact h.total.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ L))

noncomputable def assembly :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap W)
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr ⟨h.direct,h.total⟩)

noncomputable def scale (r : ℝ) : L →L[ℝ] L :=
  ((DirectSum.toModule ℝ ℕ (M := fun j => W j) L (fun j => (r^(j+1)) • (W j).subtype)).comp
    h.assembly.symm.toLinearMap).toContinuousLinearMap

theorem on_layer (r : ℝ) {k : ℕ} {x : L} (m : x ∈ W k) : h.scale r x = (r^(k+1)) • x := by
  have a : h.assembly (DirectSum.lof ℝ ℕ (fun j => W j) k ⟨x,m⟩) = x :=
    DirectSum.coeLinearMap_lof W k ⟨x,m⟩
  have b := h.assembly.symm_apply_eq.mpr a.symm
  rw [scale,LinearMap.coe_toContinuousLinearMap',LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    b,DirectSum.toModule_lof]
  rfl

theorem scale_lie (r : ℝ) (x y : L) : h.scale r (B x y) = B (h.scale r x) (h.scale r y) := by
  induction x using h.induction with
  | zero => simp
  | add x z a b => rw [map_add,LinearMap.add_apply,map_add,a,b,map_add,map_add,LinearMap.add_apply]
  | mem j x m =>
    induction y using h.induction with
    | zero => simp
    | add y z a b => rw [map_add,map_add,a,b,map_add,map_add]
    | mem k y p =>
      rw [h.on_layer r (h.bracket _ m _ p),h.on_layer r m,h.on_layer r p,map_smul B,
        LinearMap.smul_apply,map_smul,smul_smul,← pow_add]
      congr 2
      omega

theorem equivariant (g : C) (r : ℝ) (x : L) :
    h.scale r (A.act g x) = A.act g (h.scale r x) := by
  induction x using h.induction with
  | zero => simp
  | add x z a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mem j x m => rw [h.on_layer r (h.grade g j x m),h.on_layer r m,map_smul]

end QINilpotent.PaperII.Audit.Positive
