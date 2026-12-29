module

public import QINilpotent.PaperI.BoxObstruction.Theorem

/-! The logarithm of a substitution preserves every stratum. No invertibility on the generators is needed. -/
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
namespace Substitution
omit [FiniteDimensional ℝ V]

noncomputable def logMap (A : V →ₗ[ℝ] V) := (e.logHom e (U.act A) (U.cont A)).toLinearMap

theorem on_generators (A : V →ₗ[ℝ] V) (x : V) :
    U.logMap A (i x) = i (A x) := H.log_lift (U.cont A) (U.lift A) x

theorem on_ad (A : V →ₗ[ℝ] V) (x y : L) :
    U.logMap A (e.ad x y) = e.ad (U.logMap A x) (U.logMap A y) :=
  ExpChart.logHom_ad H.smooth H.smooth _ _ _ _

theorem on_stratum (A : V →ₗ[ℝ] V) {k : ℕ} {y : L} (hy : y ∈ stratum e i k) :
    U.logMap A y ∈ stratum e i k := by
  induction k generalizing y with
  | zero =>
    rw [stratum] at hy
    obtain ⟨x,rfl⟩ := hy
    rw [U.on_generators]
    exact mem_first_stratum _ _ _
  | succ k ih =>
    rw [stratum] at hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v,y,hy,rfl⟩ := h
      rw [U.on_ad,U.on_generators]
      exact mem_next_stratum _ (ih hy)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem on_layer (A : V →ₗ[ℝ] V) (k : ℕ) (y : L) :
    H.layer k (U.logMap A y) = U.logMap A (H.layer k y) := by
  induction y using H.layer_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mem j x hx =>
    by_cases h : j = k
    · subst k
      rw [H.layer_eq (U.on_stratum A hx),H.layer_eq hx]
    · rw [H.layer_zero h (U.on_stratum A hx),H.layer_zero h hx,map_zero]

end Substitution

end QINilpotent.PaperI.Geometry
