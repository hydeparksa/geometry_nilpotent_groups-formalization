module

public import QINilpotent.PaperI.WordComparison.Third

/-! The leading symbol on a ray of prescribed intrinsic weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {j : ℕ} {x : L}

noncomputable def rise (j : ℕ) (s : ℝ) (x : L) := P.weights (fun k => s^(k-j)) x

theorem rise_zero (h : x ∈ series C j) : rise P j 0 x = P.pr j x := by
  apply P.ext
  intro k _
  rw [rise,P.pr_weights]
  rcases lt_trichotomy k j with ha|rfl|ha
  · rw [P.kill ha h,smul_zero,P.pr_ne ha.ne]
  · rw [tsub_self,pow_zero,one_smul,P.pr_pr]
  · rw [zero_pow (by omega : k-j ≠ 0),zero_smul,P.pr_ne ha.ne']

theorem rise_eq (h : x ∈ series C j) {s : ℝ} (hs : s ≠ 0) :
    rise P j s x = P.dil s ((s⁻¹)^(j+1) • x) := by
  apply P.ext
  intro k _
  rw [rise,P.pr_weights,P.pr_dil,map_smul,smul_smul]
  rcases lt_or_ge k j with hk|hk
  · rw [P.kill hk h,smul_zero,smul_zero]
  · rw [inv_pow,← pow_sub₀ _ hs (show j+1 ≤ k+1 by omega),Nat.add_sub_add_right]

variable [FiniteDimensional ℝ L]

theorem rise_continuous (j : ℕ) : Continuous (fun z : ℝ × L => rise P j z.1 z.2) := by
  simp only [rise,P.weights_eq]
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_fst.pow _).smul ((P.pr _).continuous_of_finiteDimensional.comp continuous_snd)

theorem weighted_ray (h : x ∈ series C j) :
    Tendsto (fun n => P.dil (dy n) ((radius n)^(j+1) • x)) atTop (𝓝 (P.pr j x)) := by
  rw [← rise_zero P h]
  apply (((rise_continuous P j).tendsto (0,x)).comp (dy_small.prodMk_nhds tendsto_const_nhds)).congr'
  filter_upwards with n
  exact (rise_eq P h (dy_pos n).ne').trans (by rw [dy,inv_inv])

end QINilpotent.PaperI.Geometry
