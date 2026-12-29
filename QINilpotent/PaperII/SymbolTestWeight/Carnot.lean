module

public import QINilpotent.PaperII.SymbolTestWeight.Frame

/-! Degree bookkeeping for the dual operations. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

omit [FiniteDimensional ℝ V]

theorem test_degree (H : Stratified e D i c) (h : C ≠ 0) :
    ∃ j ≤ n*(c+1), ∃ a : Form L n, formWeight e D j a ∧ C a ≠ 0 := by
  by_contra! h'
  apply h
  apply ContinuousLinearMap.ext
  intro b
  rw [← project_sum H b,map_sum]
  exact Finset.sum_eq_zero fun j hj => h' j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (project_weight H j b)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem compare_degree {a : Form L n} (s : chainWeight e D j C) (t : formWeight e D k a)
    (h : C a ≠ 0) : j = k := by
  have eq := s 2 (by norm_num) a
  rw [t 2 (by norm_num),map_smul] at eq
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (smul_left_injective ℝ h eq.symm)

theorem degree_bound (H : Stratified e D i c) (w : chainWeight e D j C)
    (h : C ≠ 0) : j ≤ n*(c+1) := by
  obtain ⟨k,b,a,hk,m⟩ := test_degree H h
  exact (compare_degree w hk m).le.trans b

theorem cap_weight (H : Stratified e D i c) (b : chainWeight e D j B)
    {ξ : L →L[ℝ] ℝ} (t : ∀ r : ℝ, 0 < r → ξ.comp (D.linear e r) = r^k • ξ)
    (h : cap ξ n B ≠ 0) : ∃ l, j = k+l ∧ chainWeight e D l (cap ξ n B) := by
  have eq (r : ℝ) (hr : 0 < r) (a : Form L n) :
      r^k • cap ξ n B (a.compContinuousLinearMap (D.linear e r)) = r^j • cap ξ n B a := by
    have d := b r hr (wedge ξ a)
    rw [wedge_pull,t r hr,wedge_smul,map_smul] at d
    exact d
  obtain ⟨l,_,a,w,s⟩ := test_degree H h
  have e : j = k+l := by
    have z := eq 2 (by norm_num) a
    rw [w 2 (by norm_num),map_smul,smul_smul,← pow_add] at z
    exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
      (smul_left_injective ℝ s z.symm)
  refine ⟨l,e,fun r hr a => ?_⟩
  have z := eq r hr a
  rw [e,pow_add,← smul_smul] at z
  exact smul_right_injective _ (pow_ne_zero _ hr.ne') z

theorem inserted_weight (H : Stratified e D i c) (a : x ∈ stratum e i k)
    (b : chainWeight e D j C) : chainWeight e D (k+1+j) (insertAt n x C) := by
  intro r hr
  have eq : pushChain (D.linear e r) n C = r^j • C := ContinuousLinearMap.ext (b r hr)
  have he : pushChain (D.linear e r) _ (insertAt n x C) = r^(k+1+j) • insertAt n x C := by
    rw [push_insert,H.weight a hr,eq,insert_scale,map_smul,smul_smul,← pow_add]
  exact DFunLike.congr_fun he

end SymbolTest

end QINilpotent.PaperII
