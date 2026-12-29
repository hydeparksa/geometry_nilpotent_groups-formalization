module

public import QINilpotent.PaperII.ShortPair.Tests

/-! Common values of both tests define a submodule of the loss band, stable under all internal root spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open ShortDirectional
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System M T R}
    {b : R}

noncomputable def admissible (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : Loss.System M T R)
    (b : R) : Submodule ℝ V where
  carrier := {u | ∀ w ∈ d.row 0, e.ad (i u) (i w) ∈ common (tests e i d b)}
  zero_mem' := fun _ _ => by simp
  add_mem' p q w m := by
    rw [map_add,map_add,_root_.add_apply]
    exact Submodule.add_mem _ (p w m) (q w m)
  smul_mem' r _ p w m := by
    rw [map_smul,map_smul,_root_.smul_apply]
    exact Submodule.smul_mem _ r (p w m)

noncomputable def joint (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : Loss.System M T R)
    (b : R) := common (images d b) ⊓ admissible e i d b

noncomputable def potential (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : Loss.System M T R)
    (b : R) : Submodule ℝ (V →L[ℝ] V) :=
  d.part b ⊓ {
    carrier := {Y | ∀ v ∈ d.row 0, Y v ∈ joint e i d b}
    zero_mem' := fun _ _ => Submodule.zero_mem _
    add_mem' p q _ m := Submodule.add_mem _ (p _ m) (q _ m)
    smul_mem' r _ p _ m := Submodule.smul_mem _ r (p _ m) }

theorem common_flow {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ V]
    {B : V → Submodule ℝ E} {X : V →L[ℝ] V} {Y : E →L[ℝ] E}
    (k : Compatible B X Y) (t : ℝ) (u : E) (m : u ∈ common B) :
    flow Y t u ∈ common B := by
  intro v n
  have p : flow X (-t) v ≠ 0 := by
    intro z
    apply n
    rw [← flow_inverse X t v,z,map_zero]
  have r := k t _ u (m _ p)
  rwa [flow_inverse] at r

variable {d : Loss.System (fullGroup H.horizontal) T R}

theorem Actor.joint_flow (h : Actor d X) (t : ℝ) (m : x ∈ joint e i d b) :
    flow X t x ∈ joint e i d b := by
  refine ⟨common_flow (h.images b) t x m.1,fun v n => ?_⟩
  obtain ⟨A,a⟩ := acts_of_alg h.alg
  have z := common_flow (h.tests a b) t _ (m.2 _ (preserves_flow (h.row 0) (-t) _ n))
  rwa [a.flow_apply,flow_inverse] at z

theorem Actor.preserves_joint (h : Actor d X) : X ∈ preserving (joint e i d b) := by
  intro x m
  have p := flow_vector X 0 x
  rw [flow_zero] at p
  exact deriv_mem p (.of_forall fun s => h.joint_flow s m)

theorem Actor.potential (h : Actor d X) {A : V →L[ℝ] V} (m : A ∈ potential e i d b) :
    br X A ∈ potential e i d b := by
  refine ⟨h.internal.part h.transpose.internal m.1,fun v p => ?_⟩
  exact Submodule.sub_mem _ (h.preserves_joint _ (m.2 _ p)) (m.2 _ (h.row 0 _ p))

end QINilpotent.PaperII.Short
