module

public import QINilpotent.PaperI.FreeModel.Model

/-! The universal homomorphism of a free group and its differential.
In exponential coordinates the differential acts on the entire group. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Model
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Model V c)

noncomputable def generator : Generator F.e F.i c := ⟨F.H.central,F.H.total,F.maximal⟩

theorem ext {K : Type*} [Monoid K] {f g : F.G →* K}
    (h : ∀ v, f (F.H.horizontal.lift v) = g (F.H.horizontal.lift v)) : f = g :=
  F.generator.ext h

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M}
variable {n : ℕ} (C : CentralFiltration d n) (le : n ≤ c) (A : V →ₗ[ℝ] M)

noncomputable def hom : F.G →* H := F.generator.hom C le A

theorem cont : Continuous (F.hom C le A) := F.generator.cont C le A

theorem hom_lift (v : V) : F.hom C le A (F.H.horizontal.lift v) = d.exp (A v) :=
  F.generator.hom_lift C le A v

theorem hom_generator (v : V) : F.hom C le A (F.e.exp (F.i v)) = d.exp (A v) :=
  F.hom_lift C le A v

theorem unique {f : F.G →* H} (h : ∀ v, f (F.H.horizontal.lift v) = d.exp (A v)) :
    f = F.hom C le A := F.ext fun v => (h v).trans (F.hom_lift C le A v).symm

noncomputable def linear : F.L →L[ℝ] M :=
  F.e.logHom d (F.hom C le A) (F.cont C le A)

theorem exp_linear (x : F.L) : d.exp (F.linear C le A x) = F.hom C le A (F.e.exp x) :=
  F.e.exp_logHom _ _ _ _

theorem linear_lift (v : V) : F.linear C le A (F.i v) = A v := by
  apply d.exp.injective
  rw [F.exp_linear,F.hom_generator]

theorem linear_ad (x y : F.L) :
    F.linear C le A (F.e.ad x y) = d.ad (F.linear C le A x) (F.linear C le A y) :=
  ExpChart.logHom_ad F.H.smooth C.smooth _ _ x y

theorem linear_triple (u v w : V) :
    F.linear C le A (F.e.ad (F.i u) (F.e.ad (F.i v) (F.i w))) =
      d.ad (A u) (d.ad (A v) (A w)) := by
  rw [F.linear_ad,F.linear_ad,F.linear_lift,F.linear_lift,F.linear_lift]

end Model

end QINilpotent.PaperI.Geometry.Free
