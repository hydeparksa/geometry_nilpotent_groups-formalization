module

public import QINilpotent.PaperI.BoxModel.Theorem
public import QINilpotent.PaperI.NetLimits.Theorem

/-! The lifting property needed for diagonal changes of side lengths. Its uniqueness follows from horizontal generation. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)

structure Substitution where
  act : (V →ₗ[ℝ] V) → G →* G
  cont : ∀ A, Continuous (act A)
  lift : ∀ A v, act A (H.horizontal.lift v) = H.horizontal.lift (A v)

variable {H} (U : Substitution H)

omit [FiniteDimensional ℝ V]

theorem hom_on_lifts {u v : G →* G}
    (h : ∀ x, u (H.horizontal.lift x) = v (H.horizontal.lift x)) : u = v := by
  ext x
  obtain ⟨w,rfl⟩ := words_onto H x
  induction w with
  | nil => simp [wordPoint]
  | cons a w ih => rw [wordPoint,map_mul,map_mul,ih,h]

theorem Substitution.comp (A B : V →ₗ[ℝ] V) :
    U.act (A.comp B) = (U.act A).comp (U.act B) := by
  apply hom_on_lifts (H := H)
  intro x
  rw [U.lift,MonoidHom.comp_apply,U.lift,U.lift,LinearMap.comp_apply]

theorem Substitution.id : U.act LinearMap.id = MonoidHom.id G := by
  apply hom_on_lifts (H := H)
  intro x
  rw [U.lift]
  rfl

theorem Substitution.proj (A : V →ₗ[ℝ] V) (w : G) :
    H.horizontal.p (U.act A w) = A (H.horizontal.p w) :=
  H.generates.project (U.lift A) w

theorem Substitution.scale {r : ℝ} (hr : 0 < r) :
    U.act (r • LinearMap.id) = (D.δ r).toMonoidHom := by
  apply hom_on_lifts (H := H)
  intro x
  rw [U.lift]
  exact (H.scale hr x).symm

end QINilpotent.PaperI.Geometry
