module

public import QINilpotent.PaperII.Carnot.Triangular

/-! The leading term of a bracket and the terms up to weight three. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

theorem layer_ad_leading {p q : ℕ} {x y : L} (hx : x ∈ filtration e i p)
    (hy : y ∈ filtration e i q) :
    H.layer (p+q+1) (e.ad x y) = e.ad (H.layer p x) (H.layer q y) := by
  have a := H.layer_vanish (H.ad_filtration (H.tail_mem hx) hy)
    (q := p+q+1) (by omega)
  have b := H.layer_vanish (H.ad_filtration
    (stratum_le_filtration le_rfl (H.layer_mem p x)) (H.tail_mem hy))
    (q := p+q+1) (by omega)
  rw [map_sub e.ad,sub_apply,map_sub,sub_eq_zero] at a
  rw [map_sub,map_sub,sub_eq_zero] at b
  rw [a,b,H.layer_eq (H.ad_mem (H.layer_mem _ _) (H.layer_mem _ _))]

theorem layer_ad_zero (x y : L) : H.layer 0 (e.ad x y) = 0 :=
  H.layer_vanish (H.ad_filtration (H.base x) (H.base y)) (by decide)

theorem layer_ad_one (x y : L) :
    H.layer 1 (e.ad x y) = e.ad (H.layer 0 x) (H.layer 0 y) :=
  by simpa only [Nat.reduceAdd] using H.layer_ad_leading (H.base x) (H.base y)

theorem layer_ad_two (x y : L) : H.layer 2 (e.ad x y) =
    e.ad (H.layer 0 x) (H.layer 1 y) + e.ad (H.layer 1 x) (H.layer 0 y) := by
  have a := H.layer_ad_leading (H.tail_mem (H.base x)) (H.base y)
  have b := H.layer_ad_leading (H.base (H.layer 0 x)) (H.tail_mem (H.base y))
  have hx := H.ad_mem (H.layer_mem 0 x) (H.layer_mem 0 y)
  simp only [Nat.reduceAdd] at a b hx
  have c := H.layer_zero (by decide : 1 ≠ 2) hx
  have drop (x : L) : H.layer 1 (x - H.layer 0 x) = H.layer 1 x := by
    rw [map_sub,H.layer_zero (by decide : 0 ≠ 1) (H.layer_mem _ _),sub_zero]
  rw [drop,map_sub e.ad,sub_apply,map_sub] at a
  rw [drop,map_sub,map_sub,c,sub_zero,H.layer_eq (H.layer_mem _ _)] at b
  rw [b,sub_eq_iff_eq_add] at a
  rw [a,add_comm]

theorem layer_double (x y z : L) : H.layer 2 (e.ad x (e.ad y z)) =
    e.ad (H.layer 0 x) (e.ad (H.layer 0 y) (H.layer 0 z)) := by
  rw [H.layer_ad_two,H.layer_ad_one,H.layer_ad_zero,map_zero,add_zero]

variable [FiniteDimensional ℝ L]

theorem layer_product_zero (x y : L) : H.layer 0 (e.product (x,y)) = H.layer 0 x + H.layer 0 y := by
  have a := ExpChart.product_one H.smooth (H.layer 0).toContinuousLinearMap
    H.layer_ad_zero x y 1
  simpa only [one_smul] using! a

theorem layer_product_one (x y : L) : H.layer 1 (e.product (x,y)) =
    H.layer 1 x + H.layer 1 y + (1/2 : ℝ) • e.ad (H.layer 0 x) (H.layer 0 y) := by
  have a := ExpChart.product_two H.smooth (H.layer 1).toContinuousLinearMap
    (fun a b d => H.layer_vanish
      (H.ad_filtration (H.base a) (H.ad_filtration (H.base b) (H.base d))) (by decide)) x y 1
  rw [add_assoc,← H.layer_ad_one]
  simpa only [one_smul] using! a

theorem layer_product_two (x y : L) : H.layer 2 (e.product (x,y)) =
    H.layer 2 x + H.layer 2 y + (1/2 : ℝ) •
      (e.ad (H.layer 0 x) (H.layer 1 y) + e.ad (H.layer 1 x) (H.layer 0 y)) +
    (1/12 : ℝ) • e.ad (H.layer 0 x - H.layer 0 y) (e.ad (H.layer 0 x) (H.layer 0 y)) := by
  rw [map_sub e.ad,sub_apply,← H.layer_double,← H.layer_double,← H.layer_ad_two]
  exact ExpChart.product_three H.smooth (H.layer 2).toContinuousLinearMap (H.layer_kill 2 le_rfl) _ _

end QINilpotent.PaperII.Stratified
