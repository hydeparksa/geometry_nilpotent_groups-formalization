module

public import QINilpotent.PaperII.ShortSelect.First

/-! The second use of short:K. The contact identity can be tested on the whole second layer modulo the discarded brackets. This avoids decomposing the second layer into loss spaces. -/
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

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem perpendicular (x : G) : P.g x ∈ (d.row 0)ᗮ := by
  apply (Submodule.starProjection_apply_eq_zero_iff _).mp
  exact congrArg Subtype.val (P.top x)

noncomputable def layerTwo (x : G) := Q.layer 1 (P.w x)

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem layerTwo_local : LocallyLipschitz P.layerTwo :=
  (Q.layer 1).toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp P.w_local

theorem layerTwo_diff (t : d.indices) :
    ∀ᵐ x ∂μ, ∀ v, diff e i P.layerTwo x v - e'.ad (j (P.row t x)) (j (H.pansuBlock P.F x v).val)
      ∈ discarded e' j d t.val := by
  filter_upwards [P.second,ShortDirectional.tangent P.g_local H μ (d.row 0)ᗮ 0] with x s a v
  have n : P.g x - P.row t x ∈ (d.row t.val)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have g : diff e i P.g x v ∈ (d.row 0)ᗮ := a (by rw [sub_zero]; exact P.perpendicular x) _
  have b := product e' j n (H.pansuBlock P.F x v).property
  rw [map_sub,map_sub,_root_.sub_apply] at b
  unfold layerTwo
  rw [s,add_sub_right_comm]
  exact Submodule.add_mem_sup b (Submodule.smul_mem _ _ (product e' j (P.perpendicular x) g))

theorem test_condition (t : d.indices) (A : Set G) :
    condition H μ P.F A P.layerTwo (tests e' j d t.val) := by
  intro v
  filter_upwards [P.layerTwo_diff t] with x s _
  have u := s (H.cofactorField P.F v x)
  rw [H.block_cofactor P.F_lip,Submodule.coe_smul_of_tower,map_smul,map_smul] at u
  refine ⟨signed e D P.F x • P.row t x,?_⟩
  rwa [map_smul,map_smul,_root_.smul_apply]

theorem select_second (y : ShortDirectional.Irreducible (tests e' j d t.val))
    (m : A ⊆ P.s) (l : Law H μ P.F A) (c : Contributes μ e D P.F A) :
    ∃ U ⊆ A, Law H μ P.F U ∧ Contributes μ e D P.F U ∧
      ∀ᵐ x ∂μ, x ∈ U → ∀ v, diff e i (P.row t) x v ∈ admissible e' j d t.val := by
  obtain ⟨_,h⟩ := P.bounds
  obtain ⟨_,k⟩ := P.global
  obtain ⟨U,u,f,r,_,a⟩ := selection (ShortDirectional.restrict m l.measurable P.area) P.layerTwo_local
    l c k (fun x => (h x).2) y (P.test_condition t A)
  refine ⟨U,u,f,r,?_⟩
  filter_upwards [ShortDirectional.tangent (P.row_local t) H μ (admissible e' j d t.val) 0,
    P.layerTwo_diff t,P.sheet.regular,a] with x b w z g p
  apply b
  rw [sub_zero]
  intro v n y ny
  obtain ⟨v₀,rv⟩ := (H.block_bijective P.F_lip (z.mp (m (u p)))).2 ⟨v,n⟩
  have s := discarded_test y (w v₀)
  rw [rv] at s
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ (g p v₀ y ny) s

end Projected

end QINilpotent.PaperII.Short
