module

public import QINilpotent.PaperII.Carnot.StratumMap

/-! Transporting a central filtration and the space spanned by iterated
brackets along a linear map of exponential Lie algebras. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
variable {H M : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart H M} {j : V →ₗ[ℝ] M}

omit [FiniteDimensional ℝ L] in
def pull (C : CentralFiltration e c) (law : ContDiff ℝ ∞ d.product)
    (A : M →ₗ[ℝ] L) (inj : Function.Injective A)
    (br : ∀ x y, A (d.ad x y) = e.ad (A x) (A y)) : CentralFiltration d c where
  smooth := law
  stage n := (C.stage n).comap A
  start := by rw [C.start,Submodule.comap_top]
  stop := by rw [C.stop,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr inj]
  nested _ _ h := Submodule.comap_mono (C.nested h)
  lower := by
    intro x p y hy
    change A (d.ad x y) ∈ C.stage (p+1)
    rw [br]
    exact C.lower _ hy

omit [FiniteDimensional ℝ L] in
theorem map_span (A : M →ₗ[ℝ] L) (comm : ∀ v, A (j v) = i v)
    (br : ∀ x y, A (d.ad x y) = e.ad (A x) (A y)) :
    (algebraSpan d j).map A = algebraSpan e i := by
  unfold algebraSpan
  rw [Submodule.map_iSup]
  exact congrArg iSup (funext (map_stratum A LinearMap.id Function.surjective_id comm br))

end QINilpotent.PaperI.Geometry.Free
