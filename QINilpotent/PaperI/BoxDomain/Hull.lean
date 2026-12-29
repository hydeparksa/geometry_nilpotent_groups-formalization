module

public import QINilpotent.PaperI.BoxDomain.Contract

/-! Compact boxes obtained by requiring a uniform bound after all diagonal contractions. -/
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
variable {H} (U : Substitution H) [IsIsometricSMul G G] [Fintype ι]

structure Box (Q : Set G) : Prop where
  compact : IsCompact Q
  nbhd : Q ∈ 𝓝 (1:G)
  basis : ∀ j, H.horizontal.lift (f.e j) ∈ Q
  stable : ∀ A, Contracts f A → ∀ w ∈ Q, U.act A w ∈ Q

def coreBall (R : ℝ) : Set G :=
  {w | ∀ A, Contracts f A → dist 1 (U.act A w) ≤ R}

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G]

theorem coreBall_compact (R : ℝ) : IsCompact (coreBall f U R) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have cl : IsClosed (coreBall f U R) := by
    simp only [coreBall,Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.dist (U.cont A)) continuous_const
  apply (compact_ball_one D R).of_isClosed_subset cl
  intro w hw
  have h := hw _ (contracts_id f)
  rw [U.id,MonoidHom.id_apply] at h
  exact mem_closedBall.mpr ((dist_comm _ _).le.trans h)

theorem coreBall_stable (R : ℝ) (A : V →ₗ[ℝ] V) (h : Contracts f A) (w : G)
    (hw : w ∈ coreBall f U R) : U.act A w ∈ coreBall f U R := by
  intro B k
  rw [← MonoidHom.comp_apply,← U.comp]
  exact hw _ (k.comp h)

end QINilpotent.PaperI.Geometry
