module

public import QINilpotent.PaperI.BoxGap.Upper

/-! The three qualitative properties of a first-coordinate limit used in box comparison. -/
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
variable [Fintype ι] [FiniteDimensional ℝ V]
    {F : G → V} {A : V ≃ₗ[ℝ] V} {K : ℝ} {d t : ℝ}

structure Model (K : ℝ) (F : G → V) (A : V ≃ₗ[ℝ] V) : Prop where
  iso : FlagIso f A
  bound : ∀ x, ‖A x‖ ≤ K * ‖x‖
  top : ∀ w, F w - A (P.p w) ∈ f.layer 1
  line : ∀ x ∈ f.layer 1, clean f (F (P.lift x)) = clean f (A x)
  fixed : ∀ (T : G →* G) (t : ℝ), 0 < t →
    (∀ v, T (P.lift v) = P.lift (stretch f 1 t v)) → ∀ w,
      clean f (F (T w) - A (P.p (T w))) = clean f (F w - A (P.p w))

noncomputable def normalBox (f : Flag.Frame τ ι) (T : G →* G) (t : ℝ) (F : G → V) (w : G) :=
  clean f (stretch f 1 t⁻¹ (F (T w)))

variable {f P}
omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem Model.displacement (m : Model f P K F A) (ht : 0 < t) (T : G →* G)
    (act : ∀ v, T (P.lift v) = P.lift (stretch f 1 t v))
    (proj : ∀ w, P.p (T w) = stretch f 1 t (P.p w)) (w : G) :
    normalBox f T t F w - clean f (conjugateBlock f t A.toLinearMap (P.p w)) =
      t^(-(1/2 : ℝ)) • clean f (F w - A (P.p w)) := by
  rw [normalBox,conjugateBlock,LinearMap.comp_apply,LinearMap.comp_apply,← proj,LinearEquiv.coe_toLinearMap,
    ← map_sub,← map_sub,stretch_layer f (m.top _),map_smul,m.fixed T t ht act]
  rw [side,one_mul,Real.inv_rpow ht.le,← Real.rpow_neg ht.le]
  norm_num

end QINilpotent.PaperI.Geometry
