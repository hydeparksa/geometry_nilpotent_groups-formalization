module

public import QINilpotent.PaperII.Relation.Internal
public import QINilpotent.PaperII.Euler.Bracket

/-! A proper summand in the minimal example has no internal
relation. Even its subspaces meet the noncommutation hypothesis of the face test. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {E F W : Submodule ℝ V} {v w : V} {s : Set (Submodule ℝ V)}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {S : G → Prop}
open Assignment
variable {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d : ι}

omit [FiniteDimensional ℝ L] in
theorem independent_pair {v w : V} (h : LinearIndependent ℝ ![v,w]) :
    simple ![v,w] ≠ 0 := by
  intro t
  apply h.ne_zero 1
  apply form_sep
  intro ξ
  rw [map_zero]
  have z : ∑ j : Fin 2, ![ξ w,-ξ v] j • ![v,w] j = 0 := by
    rw [Fin.sum_univ_two]
    change ξ w • v + (-ξ v) • w = 0
    apply form_sep
    intro η
    have e := DFunLike.congr_fun t (area η ξ)
    rw [simple_apply,area_apply] at e
    change η v * ξ w - η w * ξ v = 0 at e
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul]
    linarith
  exact Fintype.linearIndependent_iff.mp h _ z 0

theorem no_relation (r : Decomposition H.horizontal R)
    (n : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B)
    (nz : R j ≠ ⊥) (pr : R j ≠ ⊤) {z : Chain (R j) 2}
    (h : RelationOn e (i.comp (R j).subtype) z) : z = 0 := by
  by_contra ne
  obtain ⟨_,hf,hi⟩ := n.bilip
  obtain ⟨d,k⟩ := internal (μ := μ) r hf hi h ne
  have t := k.trivial H n irr
  rw [← k.fixed H hf n.essential] at t
  exact t.elim nz pr

theorem noncommuting (r : Decomposition H.horizontal R)
    (n : Normalised H.horizontal μ B) (irr : irreducibleBlocks H.horizontal μ B)
    (nz : R j ≠ ⊥) (pr : R j ≠ ⊤) (le : E ≤ R j) :
    Euler.Noncommuting e (i.comp E.subtype) := by
  intro x y h p
  let f := Submodule.inclusion le
  have t : LinearIndependent ℝ ![f x,f y] := by
    have m := h.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective le))
    rwa [show f ∘ ![x,y] = ![f x,f y] by funext l; fin_cases l <;> rfl] at m
  apply independent_pair t
  apply no_relation r n irr nz pr
  intro α
  obtain ⟨ξ,rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ L ℝ (0 : Fin 1)).surjective α
  rw [simple_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change ce e (cov ξ) _ = _
  rw [ce_cov H]
  change -ξ (e.ad ((i.comp E.subtype) x) ((i.comp E.subtype) y)) = 0
  rw [p,map_zero,neg_zero]

end QINilpotent.PaperII.Relation
