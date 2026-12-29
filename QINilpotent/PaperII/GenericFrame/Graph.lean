module

public import QINilpotent.PaperII.GenericFrame.Exchange

/-! At a transverse projection the combined rank condition says
exactly that the second frame lies on the first graph. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L M : E →L[ℝ] V} {P : V →L[ℝ] W} {R S : Submodule ℝ V}
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {l m : Z → E →L[ℝ] V}
variable {D F : R →L[ℝ] S} {X : Submodule ℝ (R →L[ℝ] S)}

noncomputable def axis (R : Submodule ℝ V) (A : V →L[ℝ] V) (L : E →L[ℝ] V) :=
  R.orthogonalProjectionOnto.comp (A.comp L)

noncomputable def joint (R S : Submodule ℝ V) :=
  R.orthogonalProjectionOnto.prod S.orthogonalProjectionOnto

noncomputable def name (R S : Submodule ℝ V) (A : V →L[ℝ] V) (L : E →L[ℝ] V) :=
  GraphLabel.read (axis R A L) (axis S A L)

def Lies (D : R →L[ℝ] S) (A : V →L[ℝ] V) (L : E →L[ℝ] V) :=
  GraphLabel.Represents (axis R A L) (axis S A L) D

omit [FiniteDimensional ℝ E] in
theorem Transverse.lies (p : Transverse R A L) (S : Submodule ℝ V) :
    Lies (name R S A L) A L :=
  GraphLabel.represents p _

omit [FiniteDimensional ℝ E] in
theorem Lies.unique (p : Transverse R A L) (e : Lies D A L) : name R S A L = D :=
  GraphLabel.Represents.unique e p

omit [FiniteDimensional ℝ E] in
theorem Transverse.joint (t : Transverse R A L) (S : Submodule ℝ V) :
    Function.Injective ((joint R S).comp (A.comp L)) := by
  intro x y e
  have b := congrArg Prod.fst e
  exact t.1 b

omit [FiniteDimensional ℝ E] in
theorem implies (p : Transverse R A L) (e : Lies D A L) :
    Compatible (joint R S) A L M ↔ Lies D A M := by
  rw [compatible (p.joint S)]
  constructor
  · intro h z
    obtain ⟨y,b⟩ := h z
    have r := congrArg Prod.fst b
    have s := congrArg Prod.snd b
    exact s.symm.trans ((e y).trans (congrArg D r))
  intro h z
  obtain ⟨y,r⟩ := p.2 (axis R A M z)
  exact ⟨y,Prod.ext r ((e y).trans ((congrArg D r).trans (h z).symm))⟩

omit [FiniteDimensional ℝ E] in
theorem iff_name (p : Transverse R A L) (q : Transverse R A M) :
    Compatible (joint R S) A L M ↔ name R S A M = name R S A L := by
  rw [implies p (p.lies S)]
  exact ⟨Lies.unique q,fun h => h ▸ q.lies S⟩

end QINilpotent.PaperII.GenericFrame
