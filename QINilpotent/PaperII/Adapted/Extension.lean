module

public import QINilpotent.PaperII.Adapted.Words

/-! Each invertible horizontal substitution preserving the kernel
of evaluation gives a graded Lie automorphism. Checking brackets
against the generators suffices by Jacobi. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Action V W} {q : W →ₗ[ℝ] L}

open Variation
open scoped TensorProduct

structure Lift (e : ExpChart G L) (i : V →ₗ[ℝ] L) (a : V →L[ℝ] V)
    (A : L →ₗ[ℝ] L) : Prop where
  first : ∀ v, A (i v) = i (a v)
  generator : ∀ v y, A (e.ad (i v) y) = e.ad (i (a v)) (A y)

variable (H : Stratified e D i c) {a : V →L[ℝ] V} {A : L →ₗ[ℝ] L}

omit [FiniteDimensional ℝ V] in
theorem Lift.graded (h : Lift e i a A) (j : ℕ) : ∀ x ∈ stratum e i j, A x ∈ stratum e i j := by
  induction j with
  | zero =>
    rw [stratum]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(h.first x).symm⟩
  | succ j ih =>
    intro x hx
    rw [stratum] at hx
    induction hx using Submodule.span_induction with
    | mem x h' =>
      obtain ⟨v,y,hy,rfl⟩ := h'
      rw [h.generator]
      exact mem_next_stratum _ (ih _ hy)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
    | smul t x _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u

omit [FiniteDimensional ℝ V] in
include H in
theorem Lift.bracket (h : Lift e i a A) (x y : L) : A (e.ad x y) = e.ad (A x) (A y) := by
  let S : Submodule ℝ L := {
    carrier := {z | ∀ w, A (e.ad z w) = e.ad (A z) (A w)}
    zero_mem' := by intro w; simp
    add_mem' := by
      intro u v hu hv w
      rw [map_add,add_apply,map_add,hu w,hv w,map_add,map_add,add_apply]
    smul_mem' := by
      intro r u hu w
      rw [map_smul,smul_apply,map_smul,hu w,map_smul,map_smul,smul_apply] }
  have eq : S = ⊤ := by
    refine H.eq_top (fun v w => by rw [h.generator,h.first]) ?_
    intro v z hz w
    have d := ExpChart.ad_leibniz H.smooth (i v) z w
    rw [eq_sub_iff_add_eq.mpr d.symm,map_sub,h.generator,hz w,hz _,h.generator,
      h.generator,ExpChart.ad_leibniz H.smooth,add_sub_cancel_right]
  exact (show x ∈ S from eq.symm ▸ Submodule.mem_top) y

include H in
theorem Lift.onto {b : V ≃ₗ[ℝ] V} (h : Lift e i (operator b) A) :
    Function.Surjective A := by
  apply LinearMap.range_eq_top.mp
  apply H.eq_top
  · intro v
    obtain ⟨w,rfl⟩ := b.surjective v
    exact ⟨i w,h.first w⟩
  · rintro v _ ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := b.surjective v
    exact ⟨e.ad (i w) x,h.generator _ _⟩

variable [FiniteDimensional ℝ L]

theorem Lift.realise {b : V ≃ₗ[ℝ] V} (h : Lift e i (operator b) A) :
    Realises H b A.toContinuousLinearMap := by
  have onto := h.onto H
  let d := LinearEquiv.ofBijective A ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩
  exact realise_of_inverse H (B := d.symm.toLinearMap.toContinuousLinearMap)
    d.symm_apply_apply d.apply_symm_apply (h.bracket H) h.graded h.first

end QINilpotent.PaperII.Adapted
