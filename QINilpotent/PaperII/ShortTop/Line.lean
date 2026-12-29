module

public import QINilpotent.PaperII.ShortUpper.Recovery
public import QINilpotent.PaperII.ShortLeaves.Project
public import QINilpotent.PaperII.Highest.Planes

/-! Paper II, short:line. A single commuting pair on the highest space suffices. The construction uses no irreducibility for the principal subgroup. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open RowCriterion
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {K J : ℝ≥0} {g : G} {a : V ≃ₗ[ℝ] V} {U : G ≃* G} {z : H.horizontal.H E}
theorem single_top (p : Generated M Y μ) : Single M (hSpace T μ) := by
  intro a h
  rw [orbit_eq p.torus p.closed p.polar p.regular p.highest,← Loss.highest_orbit p]
  exact ⟨operator a,⟨a,h,rfl⟩,rfl⟩

theorem top_scaled (p : Generated M Y μ) (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (l : (Loss.full p.toChamber u s).indices) :
    Projection.Scaled (parameter (Loss.full p.toChamber u s) l) := by
  by_cases t : (Loss.full p.toChamber u s).part l.val = ⊥
  · intro z h
    exact (h (Subtype.ext ((Submodule.mem_bot ℝ).mp (t.le z.property)))).elim
  exact HighestSpace.row_scaled p u s l t

namespace Context

theorem commuting (r : Context H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (d : 2 ≤ finrank ℝ (hSpace T μ)) :
    ¬ Euler.Noncommuting e (i.comp (hSpace T μ).subtype) := by
  intro b
  obtain ⟨_,hf,hi⟩ := r.normal.bilip
  have a := r.irreducible.full H hf hi
  have w := weight_nonzero p.torus p.closed r.polar p.regular a p.highest r.noncompact
  have k := Face.leaf_euler H p.closed le_rfl d b
  have z := Face.top_test r.polar (.self _) p.torus p.regular s u w k
  exact CompactCase.failure r.normal (Coercivity.global_of_tests vol r.polar a r.third (.inr z))

theorem line (r : Context H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T)) :
    finrank ℝ (hSpace T μ) = 1 := by
  have m : 0 < finrank ℝ (hSpace T μ) := Module.finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr u.occurs)
  by_contra n
  let d := Loss.full p.toChamber u s
  have t : d.row 0 = hSpace T μ := Loss.full_top p.toChamber u s
  have g : Single (fullGroup H.horizontal) (d.row 0) := by rw [t]; exact single_top p
  have z : d.row 0 ≠ ⊥ := by rw [t]; exact u.occurs
  obtain ⟨_,hf,hi⟩ := r.normal.bilip
  have b : d.row 0 ≠ ⊤ := by
    rw [t]
    exact RowLeaves.proper p.toChamber p.highest (r.irreducible.full H hf hi) r.noncompact
  obtain ⟨P⟩ := r.projected d z b g.rank
  have q : ¬ Euler.Noncommuting e (i.comp (d.row 0).subtype) := by
    rw [t]
    exact r.commuting p u s (by omega)
  unfold Euler.Noncommuting at q
  push Not at q
  obtain ⟨x,y,k,h⟩ := q
  have v : (H.leafChart (d.row 0)).ad (leafIncl e i (d.row 0) x) (leafIncl e i (d.row 0) y) = 0 := by
    apply Subtype.ext
    exact ((included H (d.row 0)).lie _ _).trans h
  obtain ⟨σ,f,a,_⟩ := HighestSpace.direction (H.leaf (d.row 0)) k v
  exact P.impossible (σ := σ) ⟨g,f,a,top_scaled p u s⟩

end Context

end QINilpotent.PaperII.Short
