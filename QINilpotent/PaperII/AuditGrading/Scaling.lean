module

public import QINilpotent.PaperII.AuditGrading.Layers

/-! The diagonal linear action of the positive reals preserves the bracket. Finite support of the grading includes the zero-dimensional case. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c)

include h in
theorem complement (j : ℕ) : IsCompl (W j) (⨆ k, ⨆ _ : k ≠ j, W k) := by
  refine ⟨h.direct j,codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← h.total]
  apply iSup_le
  intro k
  rcases eq_or_ne k j with rfl|a
  · exact le_sup_left
  exact (le_iSup₂ (f := fun n (_ : n ≠ j) => W n) k a).trans le_sup_right

noncomputable def proj (j : ℕ) := (W j).projection _ (h.complement j)

noncomputable def linear (r : ℝ) : L →ₗ[ℝ] L :=
  ∑ j ∈ Finset.range c, (r^(j+1)) • h.proj j

theorem on_layer (r : ℝ) {j : ℕ} {x : L} (a : x ∈ W j) : h.linear r x = (r^(j+1)) • x := by
  rcases lt_or_ge j c with lt|ge
  · rw [linear,LinearMap.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr lt)]
    · rw [LinearMap.smul_apply,proj,Submodule.projection_apply_of_mem_left _ a]
    intro k _ n
    have z : h.proj k x = 0 := (Submodule.projection_apply_eq_zero_iff (h.complement k)).mpr
      ((le_iSup₂ (f := fun m (_ : m ≠ k) => W m) j n.symm) a)
    rw [LinearMap.smul_apply,z,smul_zero]
  rw [h.high ge,Submodule.mem_bot] at a
  simp [a]

theorem on_horizontal (r : ℝ) (v : V) : h.linear r (i v) = i (r • v) := by
  have a : i v ∈ W 0 := by rw [h.start]; exact LinearMap.mem_range_self _ _
  rw [h.on_layer r a,zero_add,pow_one,map_smul]

theorem multiply (r s : ℝ) (x : L) : h.linear r (h.linear s x) = h.linear (r*s) x := by
  induction x using h.induction with
  | zero => simp
  | add x y a b => rw [map_add,map_add,a,b,map_add]
  | mem j x m => rw [h.on_layer s m,map_smul,h.on_layer r m,h.on_layer _ m,
      smul_smul,mul_comm r s,mul_pow]

theorem unit (x : L) : h.linear 1 x = x := by
  induction x using h.induction with
  | zero => simp
  | add x y a b => rw [map_add,a,b]
  | mem j x m => rw [h.on_layer _ m,one_pow,one_smul]

theorem bracket (r : ℝ) (x y : L) : h.linear r (e.ad x y) = e.ad (h.linear r x) (h.linear r y) := by
  induction x using h.induction with
  | zero => simp
  | add x y a b => rw [map_add,map_add,add_apply,map_add,a,b,map_add,add_apply]
  | mem j x m =>
    induction y using h.induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
    | mem k y n =>
      rw [h.on_layer _ (h.ad m n),h.on_layer _ m,h.on_layer _ n,map_smul,add_comm j k,
        map_smul,smul_apply,smul_smul,← pow_add]
      congr 2
      omega

end QINilpotent.PaperII.Audit.Layers
