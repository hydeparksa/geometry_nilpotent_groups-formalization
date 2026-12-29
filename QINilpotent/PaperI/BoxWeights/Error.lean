module

public import QINilpotent.PaperI.BoxWeights.Norm

/-! Interpolation costs only a constant factor on a fixed compact box containing the chosen generators. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)

noncomputable def fit (X : G → V) : V →ₗ[ℝ] V :=
  interpolate f (fun j => X (P.lift (f.e j)))

noncomputable def remainderMap (X : G → V) (w : G) : V :=
  X w - fit f P X (P.p w)

theorem fit_block (X : G → V) : IsBlock f (fit f P X) := interpolate_block f _

theorem remainder_zero (X : G → V) (j : ι) :
    piece f (f.w j) (remainderMap f P X (P.lift (f.e j))) = 0 := by
  rw [remainderMap,Horizontal.lift,P.proj,fit,interpolate_eval,map_sub,
    piece_self f (piece_mem f _ _),Horizontal.lift,sub_self]

theorem fit_bound [Fintype ι] [FiniteDimensional ℝ V]
    {Q : Set G} (hQ : IsCompact Q) (hgen : ∀ j, P.lift (f.e j) ∈ Q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : G → V) (A : V →ₗ[ℝ] V) (b : ℝ), IsBlock f A → 0 ≤ b →
      (∀ w ∈ Q, ‖X w - A (P.p w)‖ ≤ b) → ∀ w ∈ Q, ‖remainderMap f P X w‖ ≤ C*b := by
  obtain ⟨K,hK,k⟩ := interpolate_bound f
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn P.cont.continuousOn
  refine ⟨1 + K * max M 0,le_add_of_nonneg_right (by positivity),?_⟩
  intro X A b ha hb h w hw
  have t := k (fun j => X (P.lift (f.e j)) - A (f.e j)) b hb (fun j => by
    simpa only [Horizontal.lift,P.proj] using h _ (hgen j)) (P.p w)
  rw [interpolate_sub f _ ha,LinearMap.sub_apply] at t
  change ‖fit f P X _ - _‖ ≤ _ at t
  rw [remainderMap,← sub_sub_sub_cancel_right _ _ (A (P.p w))]
  refine (norm_sub_le _ _).trans ((add_le_add (h w hw) (t.trans
    (mul_le_mul_of_nonneg_left ((hM w hw).trans (le_max_left M 0)) (by positivity)))).trans_eq ?_)
  ring

end QINilpotent.PaperI.Geometry
