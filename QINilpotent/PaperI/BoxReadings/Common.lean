module

public import QINilpotent.PaperI.BoxReadings.Naturality

/-! The cleaned substitution has no effect after taking either of the prescribed cubic readings. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℝ} {a b d : ℚ} {x y z : V}
variable {q} (hq : Realises H τ q)
include hq

omit [FiniteDimensional ℝ V] in
theorem clean_triples {a : L} (ha : a ∈ stratum e i 2) :
    q (U.logMap (clean f) a) = q a := by
  let S := (q.comp (U.logMap (clean f)) - q).ker
  have g : stratum e i 2 ≤ S := by
    refine third_le H (fun x y z => ?_)
    change q (U.logMap (clean f) (H.tensor.T x y z)) - q (H.tensor.T x y z) = 0
    have eq := H.tensor_map (U.cont _) (U.lift (clean f)) x y z
    change H.tensor.T _ _ _ = U.logMap (clean f) _ at eq
    rw [← eq,hq,hq,τ.congr_mod_common (clean_diff f x) (clean_diff f y) (clean_diff f z),sub_self]
  exact sub_eq_zero.mp (g ha)

omit [FiniteDimensional ℝ V] in
theorem clean_brackets (v : V) {a : L} (ha : a ∈ stratum e i 1) :
    q (e.ad (i v) (U.logMap (clean f) a)) = q (e.ad (i v) a) := by
  let b := q.comp (e.ad (i v)).toLinearMap
  let S := (b.comp (U.logMap (clean f)) - b).ker
  have g : stratum e i 1 ≤ S := by
    refine second_le (fun x y => ?_)
    change q (e.ad (i v) (U.logMap (clean f) (e.ad (i x) (i y)))) -
      q (e.ad (i v) (e.ad (i x) (i y))) = 0
    rw [U.on_ad,U.on_generators,U.on_generators,← H.tensor_eval,← H.tensor_eval,hq,hq,
      τ.congr_mod_common (show v-v ∈ τ.common by simp) (clean_diff f x) (clean_diff f y),sub_self]
  exact sub_eq_zero.mp (g ha)

theorem clean_w (g : G) (v : V) :
    q (H.truncation.w (U.act (clean f) g) v) = q (H.truncation.w g v) := by
  change q (H.second (e.exp.symm _) _) = q (H.second (e.exp.symm _) _)
  rw [U.log_act,H.second_eval,H.second_eval,U.on_layer]
  exact clean_brackets U f hq _ (H.layer_mem _ _)

theorem clean_z (g : G) :
    q (H.truncation.z (U.act (clean f) g)) = q (H.truncation.z g) := by
  rw [U.on_z]
  exact clean_triples U f hq (Substitution.z_mem H _)

end QINilpotent.PaperI.Geometry
