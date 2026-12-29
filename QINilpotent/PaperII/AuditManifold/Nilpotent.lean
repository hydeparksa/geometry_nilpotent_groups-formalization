module

public import QINilpotent.PaperII.AuditManifold.Stratification

/-! The lower central series lies in the tails of the grading. Thus nilpotence needs no additional hypothesis. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Stratification
open Module LieModule Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] [FiniteDimensional ℝ E] (h : Stratification I j W c)

attribute [local instance] lie_three
include h

theorem lower_estimate (n : ℕ) :
    (lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) n).toSubmodule ≤
      ⨆ k : {i : ℕ // n ≤ i}, W k.val := by
  induction n with
  | zero =>
    rw [lowerCentralSeries_zero,LieSubmodule.top_toSubmodule,← h.total]
    exact iSup_le fun k => le_iSup (fun i : {i : ℕ // 0 ≤ i} => W i.val) ⟨k,Nat.zero_le k⟩
  | succ n ih =>
    rw [lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,hy,rfl⟩
    have ax : x ∈ ⨆ i, W i := by rw [h.total]; exact Submodule.mem_top
    refine Submodule.iSup_induction W
      (motive := fun u => ⁅u,y⁆ ∈ ⨆ k : {i : ℕ // n+1 ≤ i}, W k.val) ax ?_ ?_ ?_
    · intro i x hx
      refine Submodule.iSup_induction (fun k : {i : ℕ // n ≤ i} => W k.val)
        (motive := fun u => ⁅x,u⁆ ∈ ⨆ k : {i : ℕ // n+1 ≤ i}, W k.val) (ih hy) ?_ ?_ ?_
      · intro k y ky
        exact Submodule.mem_iSup_of_mem ⟨i+k.val+1,by omega⟩ (h.bracket hx ky)
      · simp
      · intro u v hu hv
        rw [lie_add]
        exact Submodule.add_mem _ hu hv
    · simp
    · intro u v hu hv
      rw [add_lie]
      exact Submodule.add_mem _ hu hv

theorem lower_zero :
    lowerCentralSeries ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) c = ⊥ := by
  apply LieSubmodule.toSubmodule_injective
  rw [LieSubmodule.bot_toSubmodule]
  exact bot_unique ((h.lower_estimate c).trans (iSup_le fun k => (h.high k.property).le))

theorem nilpotent : LieRing.IsNilpotent (GroupLieAlgebra I G) :=
  LieModule.IsNilpotent.mk _ h.lower_zero

end QINilpotent.PaperII.Audit.Stratification
