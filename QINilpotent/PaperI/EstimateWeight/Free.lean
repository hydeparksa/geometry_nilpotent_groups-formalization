module

public import QINilpotent.PaperI.EstimateWeight.Basic
public import QINilpotent.PaperI.FreeModel.Substitution

/-! Positive integral weights on a basis of the free generators determine
a grading. The spanning argument takes place in the unit stratification. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]

theorem homogeneous_span (H : Stratified e δ i c) {ι : Type*} [Fintype ι]
    (v : Basis ι ℝ V) (w : ι → ℕ) (hw : ∀ j, 0 < w j)
    (T : ℝ → L →L[ℝ] L)
    (ad : ∀ r x y, T r (e.ad x y) = e.ad (T r x) (T r y))
    (eig : ∀ r j, T r (i (v j)) = r ^ w j • i (v j)) :
    Submodule.span ℝ {x | ∃ n : ℕ, 0 < n ∧ ∀ r, T r x = r ^ n • x} = ⊤ := by
  let S := {x | ∃ n : ℕ, 0 < n ∧ ∀ r, T r x = r ^ n • x}
  have first (j : ι) : i (v j) ∈ Submodule.span ℝ S :=
    Submodule.subset_span ⟨w j,hw j,fun r => eig r j⟩
  have step (j : ι) (y : L) (hy : y ∈ Submodule.span ℝ S) :
      e.ad (i (v j)) y ∈ Submodule.span ℝ S := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n,hn,ey⟩ := hy
      refine Submodule.subset_span ⟨w j+n,by omega,fun r => ?_⟩
      rw [ad,eig,ey,map_smul,map_smul,smul_apply,smul_smul,pow_add,mul_comm]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  apply H.eq_top
  · intro x
    rw [← v.sum_repr x, _root_.map_sum]
    exact Submodule.sum_mem _ (fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (first j))
  intro x y hy
  change e.ad.flip y (i x) ∈ Submodule.span ℝ S
  rw [← v.sum_repr x, _root_.map_sum,_root_.map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (step j y hy)

omit [IsTopologicalGroup G] in
theorem homogeneous_basis [FiniteDimensional ℝ L] {S : Set L} (h : Submodule.span ℝ S = ⊤) :
    ∃ b : Basis (Fin (finrank ℝ L)) ℝ L, ∀ j, b j ∈ S := by
  classical
  obtain ⟨s,hs,eq,li⟩ := exists_linearIndependent ℝ S
  have gen : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → L)) := by
    rw [Subtype.range_coe,eq,h]
  let b := Basis.mk li gen
  have : Finite s := li.finite
  let := Fintype.ofFinite s
  let f := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex f,fun j => ?_⟩
  rw [Basis.reindex_apply,show b _ = _ from Basis.mk_apply li gen (f.symm j)]
  exact hs (f.symm j).property

open Geometry.Free

theorem free_scale {ι : Type*} [Fintype ι] (F : Model V c)
    (v : Basis ι ℝ V) (w : ι → ℕ) (hw : ∀ j, 0 < w j) :
    ∃ A : GradedScale F.e, ∀ r j, A.act r (F.i (v j)) = r ^ w j • F.i (v j) := by
  let T (r : ℝ) := v.constr ℝ (fun j => r ^ w j • F.i (v j))
  let D (r : ℝ) := F.linear F.H.central le_rfl (T r)
  have eig (r : ℝ) (j : ι) : D r (F.i (v j)) = r ^ w j • F.i (v j) := by
    unfold D T
    rw [F.linear_lift,v.constr_basis]
  obtain ⟨b,hb⟩ := homogeneous_basis
    (homogeneous_span F.H v w hw D (fun r => F.linear_ad _ _ (T r)) eig)
  choose a ha h using hb
  refine ⟨⟨D,b,a,ha,fun r j => h j r,?_⟩,eig⟩
  intro r x y
  apply F.e.exp.injective
  simp only [D, ExpChart.product, F.exp_linear, Homeomorph.apply_symm_apply, map_mul]

end QINilpotent.PaperI.Estimates
