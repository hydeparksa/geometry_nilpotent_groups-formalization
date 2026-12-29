module

public import QINilpotent.PaperII.AuditExamples.Bracket

/-! The two horizontal generators, their bracket and the last central layer form a direct sum. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : Plane →ₗ[ℝ] Z)

variable (Z)

noncomputable def incl : Plane →ₗ[ℝ] L Z := LinearMap.inl _ _ _

noncomputable def second : ℝ →ₗ[ℝ] L Z :=
  (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)

noncomputable def third : Z →ₗ[ℝ] L Z :=
  (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)

noncomputable def layers : ℕ → Submodule ℝ (L Z)
  | 0 => (incl Z).range
  | 1 => (second Z).range
  | 2 => (third Z).range
  | _+3 => ⊥

noncomputable def project : ℕ → Module.End ℝ (L Z)
  | 0 => (incl Z).comp (LinearMap.fst _ _ _)
  | 1 => (second Z).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  | 2 => (third Z).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  | _+3 => 0

variable {Z}

theorem split (x : L Z) :
    incl Z x.1 + second Z x.2.1 + third Z x.2.2 = x := by
  ext <;> simp [incl,second,third]

theorem total : (⨆ k, layers Z k) = ⊤ := by
  apply top_unique
  intro x _
  rw [← split x]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_iSup_of_mem 0 ⟨_,rfl⟩) (Submodule.mem_iSup_of_mem 1 ⟨_,rfl⟩))
    (Submodule.mem_iSup_of_mem 2 ⟨_,rfl⟩)

theorem projection {x : L Z} {k : ℕ} (a : x ∈ layers Z k) (j : ℕ) :
    project Z j x = if j = k then x else 0 := by
  match k with
  | 0 | 1 | 2 =>
    rw [layers] at a
    obtain ⟨v,rfl⟩ := a
    match j with
    | 0 | 1 | 2 | _+3 => simp [project,incl,second,third]
  | k+3 =>
    rw [layers,Submodule.mem_bot] at a
    simp [a]

theorem direct : iSupIndep (layers Z) := by
  intro j
  have b : (⨆ k, ⨆ _ : k ≠ j, layers Z k) ≤ LinearMap.ker (project Z j) :=
    iSup_le fun k => iSup_le fun n => fun _ a =>
      LinearMap.mem_ker.mpr ((projection a j).trans (ite_eq_right n.symm))
  apply Submodule.disjoint_def.mpr
  intro x m t
  exact ((projection m j).trans (ite_eq_left rfl)).symm.trans (LinearMap.mem_ker.mp (b t))

end QINilpotent.PaperII.Audit.Examples
