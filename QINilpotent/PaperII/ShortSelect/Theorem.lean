module

public import QINilpotent.PaperII.ShortSelect.Second

/-! A nonzero loss satisfies both tests. Otherwise clear the losses in increasing order and contradict the end-leaf lemma. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open ShortDirectional
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)
    {t : d.indices} {A : Set G}

namespace Projected

theorem clear_row (y : ShortDirectional.Irreducible (images d t.val))
    (q : ShortDirectional.Irreducible (tests e' j d t.val)) (b : potential e' j d t.val = ⊥)
    (m : A ⊆ P.s) (l : Law H μ P.F A) (c : Contributes μ e D P.F A)
    (z : ∀ᵐ x ∂μ, x ∈ A → Clear d (P.u x) t) :
    ∃ U ⊆ A, Law H μ P.F U ∧ Contributes μ e D P.F U ∧
      ∀ᵐ x ∂μ, x ∈ U → P.u x t = 0 := by
  obtain ⟨B,h,f,w,o⟩ := P.select_first y m l c z
  obtain ⟨U,u,p,k,r⟩ := P.select_second q (h.trans m) f w
  refine ⟨U,u.trans h,p,k,?_⟩
  filter_upwards [P.row_diff t,P.sheet.regular,z,o,r] with x a g z₀ c₁ c₂ n
  have v := m (h (u n))
  have s : (P.u x t).val ∈ potential e' j d t.val := by
    refine ⟨(P.u x t).property,fun y j₀ => ?_⟩
    obtain ⟨y₀,h₀⟩ := (H.block_bijective P.F_lip (g.mp v)).2 ⟨y,j₀⟩
    have d₀ : diff e i (P.row t) x y₀ ∈ joint e' j d t.val := ⟨c₁ (u n) _,c₂ n _⟩
    rwa [a v (z₀ (h (u n))),h₀] at d₀
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp (b.le s))

theorem clear_set (y : ∀ t : d.indices, ShortDirectional.Irreducible (images d t.val))
    (q : ∀ t : d.indices, ShortDirectional.Irreducible (tests e' j d t.val))
    (b : ∀ t : d.indices, potential e' j d t.val = ⊥)
    (S : Finset d.indices)
    (p : ∀ t ∈ S, ∀ s : d.indices, d.height s.val < d.height t.val → s ∈ S) :
    ∃ U ⊆ P.s, Law H μ P.F U ∧ Contributes μ e D P.F U ∧
      ∀ᵐ x ∂μ, x ∈ U → ∀ t ∈ S, P.u x t = 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨P.s,subset_rfl,P.sheet.law,P.sheet.nz,ae_of_all _ fun _ _ _ a => by simp [h] at a⟩
    obtain ⟨t,m,w⟩ := S.exists_max_image (fun s => d.height s.val) h
    obtain ⟨A,u,l,n,o⟩ := ih _ (Finset.erase_ssubset m) (by
      intro r e s v
      have j₀ := (Finset.mem_erase.mp e).2
      exact Finset.mem_erase.mpr ⟨fun g => (w r j₀).not_gt (g ▸ v),p _ j₀ _ v⟩)
    have z : ∀ᵐ x ∂μ, x ∈ A → Clear d (P.u x) t := by
      filter_upwards [o] with x a v s r
      exact a v s (Finset.mem_erase.mpr ⟨fun g => (lt_irrefl _ (g ▸ r)),p _ m _ r⟩)
    obtain ⟨B,r,f,k,g⟩ := P.clear_row (y t) (q t) (b t) u l n z
    refine ⟨B,r.trans u,f,k,?_⟩
    filter_upwards [o,g] with x a v e s t₀
    by_cases h₀ : s = t
    · rw [h₀,v e]
    exact a (r e) _ (Finset.mem_erase.mpr ⟨h₀,t₀⟩)

include P in
theorem nonzero (y : ∀ t : d.indices, ShortDirectional.Irreducible (images d t.val))
    (q : ∀ t : d.indices, ShortDirectional.Irreducible (tests e' j d t.val)) :
    ∃ t : d.indices, potential e' j d t.val ≠ ⊥ := by
  by_contra! h
  obtain ⟨A,u,l,n,o⟩ := P.clear_set y q h Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  apply P.endleaf l n
  filter_upwards [o] with x k v using ⟨u v,funext fun t => k v _ (Finset.mem_univ t)⟩

end Projected

end QINilpotent.PaperII.Short
