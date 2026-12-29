module

public import QINilpotent.PaperII.Contact.Velocity

/-! The two nonlinear equations in weights two and three, with the
Bernoulli coefficients obtained from the inverse differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]

theorem layer_psi (j : ℕ) (hj : j ≤ 2) (k y : L) :
    H.layer j (e.psi k y) = H.layer j y +
      (1/2 : ℝ) • H.layer j (e.ad k y) + (1/12 : ℝ) • H.layer j (e.ad k (e.ad k y)) := by
  have a := ExpChart.inverse_dexp_three H.smooth (H.layer j).toContinuousLinearMap
    (H.layer_kill j hj) k (e.psi k y)
  simpa only [ExpChart.dexp_psi H.smooth] using! a

noncomputable def contactSecond (e : ExpChart G L) (X u du : L) :=
  -(e.ad X u) + (1/2 : ℝ) • e.ad u du

noncomputable def contactThird (e : ExpChart G L) (X u v du : L) :=
  -(e.ad X v) + (1/2 : ℝ) • e.ad v du + (1/12 : ℝ) • e.ad u (e.ad u du)

theorem contact_second (x : V) (k : L) (du : V) :
    H.layer 1 (contactValue e (i x) k (i du)) =
      contactSecond e (i x) (H.layer 0 k) (i du) := by
  simp only [contactValue,map_add,H.layer_psi 1 (by decide),H.layer_ad_one,
    H.layer_ad_zero,H.layer_eq (mem_first_stratum _ _ x),H.layer_eq (mem_first_stratum _ _ du),
    H.layer_zero (show 0 ≠ 1 by decide) (mem_first_stratum _ _ du),map_zero,smul_zero,
    add_zero,zero_add,contactSecond]
  rw [ExpChart.ad_skew H.smooth _ (i x)]

theorem contact_third (x : V) (k : L) (du : V) :
    H.layer 2 (contactValue e (i x) k (i du)) =
      contactThird e (i x) (H.layer 0 k) (H.layer 1 k) (i du) := by
  rw [contactValue,map_add,H.layer_psi 2 (by decide),H.layer_double]
  simp only [H.layer_ad_two,H.layer_eq (mem_first_stratum _ _ x),
    H.layer_eq (mem_first_stratum _ _ du),
    H.layer_zero (show 0 ≠ 1 by decide) (mem_first_stratum _ _ x),
    H.layer_zero (show 0 ≠ 1 by decide) (mem_first_stratum _ _ du),
    H.layer_zero (show 0 ≠ 2 by decide) (mem_first_stratum _ _ du),
    map_zero,zero_add,contactThird,add_assoc]
  rw [ExpChart.ad_skew H.smooth _ (i x)]

end QINilpotent.PaperII.Stratified
