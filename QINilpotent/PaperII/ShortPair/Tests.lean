module

public import QINilpotent.PaperII.ShortPair.Action

/-! The two tests of short:face. In the second layer discard every bracket with two outside factors, and every face bracket whose other factor misses the chosen loss. -/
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

noncomputable def images (d : Loss.System M T R) (b : R) (v : d.row 0) : Submodule ℝ V :=
  (d.band b).map (ContinuousLinearMap.apply ℝ V v.val).toLinearMap

def products (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E F : Submodule ℝ V) : Submodule ℝ L :=
  Submodule.span ℝ {z | ∃ x ∈ E, ∃ y ∈ F, e.ad (i x) (i y) = z}

noncomputable def discarded (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : Loss.System M T R) (b : R) :=
  products e i (d.row b)ᗮ (d.row 0) ⊔ products e i (d.row 0)ᗮ (d.row 0)ᗮ

noncomputable def tests (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : Loss.System M T R) (b : R)
    (v : d.row 0) : Submodule ℝ L where
  carrier := {u | ∃ z, u - e.ad (i z) (i v.val) ∈ discarded e i d b}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro u w ⟨z,h⟩ ⟨y,k⟩
    refine ⟨z+y,?_⟩
    rw [map_add,map_add,_root_.add_apply,add_sub_add_comm]
    exact Submodule.add_mem _ h k
  smul_mem' := by
    rintro t u ⟨z,h⟩
    refine ⟨t • z,?_⟩
    rw [map_smul,map_smul,_root_.smul_apply,← smul_sub]
    exact Submodule.smul_mem _ t h

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem product (e : ExpChart G L) (i : V →ₗ[ℝ] L) (m : x ∈ E) (n : y ∈ F) :
    e.ad (i x) (i y) ∈ products e i E F := Submodule.subset_span ⟨x,m,y,n,rfl⟩

omit [FiniteDimensional ℝ L] in
theorem discarded_test (v : d.row 0) : discarded e i d b ≤ tests e i d b v := by
  intro u m
  exact ⟨0,by simpa using m⟩

theorem Actor.images (h : Actor d X) (b : R) :
    Compatible (images d b) h.onFace X := by
  rintro t v _ ⟨Y,m,rfl⟩
  refine ⟨turn X Y t,h.internal.conjugate m t,?_⟩
  change flow X t (Y (flow X (-t) (flow h.onFace t v).val)) = flow X t (Y v.val)
  rw [h.onFace_flow,show flow X (-t) (flow X t v.val) = v.val by
    simpa only [neg_neg] using flow_inverse X (-t) v.val]

theorem Acts.product_flow {A : L →L[ℝ] L} (a : Acts e i X A) (p : X ∈ preserving E)
    (q : X ∈ preserving F) (t : ℝ) :
    ∀ z ∈ products e i E F, flow A t z ∈ products e i E F := by
  change products e i E F ≤ (products e i E F).comap (flow A t).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨x,m,y,n,rfl⟩
  change flow A t (e.ad (i x) (i y)) ∈ products e i E F
  rw [a.flow_apply]
  exact product e i (preserves_flow p t _ m) (preserves_flow q t _ n)

theorem Actor.tests (h : Actor d X) {A : L →L[ℝ] L} (a : Acts e i X A) (b : R) :
    Compatible (tests e i d b) h.onFace A := by
  rintro t v u ⟨z,m⟩
  refine ⟨flow X t z,?_⟩
  rw [h.onFace_flow,← a.flow_apply,← map_sub]
  obtain ⟨w,p,y,q,k⟩ := Submodule.mem_sup.mp m
  rw [← k,map_add]
  exact Submodule.add_mem_sup (a.product_flow (h.perp b) (h.row 0) t _ p)
    (a.product_flow (h.perp 0) (h.perp 0) t _ q)

theorem InternalSimple.images (s : InternalSimple d) (b : R) :
    ShortDirectional.Irreducible (images d b) :=
  s.irreducible fun _ h => ⟨_,h.images b⟩

theorem InternalSimple.tests {d : Loss.System (fullGroup H.horizontal) T R}
    (s : InternalSimple d) (b : R) : ShortDirectional.Irreducible (tests e i d b) := by
  refine s.irreducible fun _ h => ?_
  obtain ⟨A,a⟩ := acts_of_alg h.alg
  exact ⟨A,h.tests a b⟩

end QINilpotent.PaperII.Short
