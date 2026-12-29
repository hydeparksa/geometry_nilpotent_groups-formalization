module

public import QINilpotent.PaperII.SymplecticWedge.Powers

/-! The square survives on the abelian face. On the two-step face insert the central generator into the cube. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open scoped Submodule

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {u v w y z : L} {M N : Submodule ℝ L}
    {C : Chain L n} {p : Fin n → L} {A : L →L[ℝ] L}
    {x a b c d : L} {r t : ℝ} {w₀ : Fin 6 → L}
namespace Bivector

noncomputable def seven (p : Fin 6 → L) (u : L) : Chain L 7 := insertAt _ u (six p)

theorem top (p : Fin 6 → L) (u : L) :
    seven p u = (-6:ℝ) • simple (Fin.cons u (p ∘ order)) := by
  rw [seven,volume,map_smul,insert_simple]
  congr 2

theorem Carries.seven_action (h : Carries A w₀ r) (g : A u = r • u) :
    pushChain A _ (seven w₀ u) = (r^4) • seven w₀ u := by
  rw [seven,push_insert,g,h.six_action,insert_scale,map_smul,smul_smul,pow_succ' r 3]

variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {E : Submodule ℝ V} {p₀ : Fin 6 → V}

theorem four_live (H : Stratified e D i c) (l : LinearIndependent ℝ p₀) (h : ∀ j, p₀ j ∈ E)
    (t : Path.Commutes e i E) :
    four (i ∘ p₀) ∈ cyclesOn H (leafSpace e i E) 4 ∧
    four (i ∘ p₀) ∉ boundsOn H (leafSpace e i E) 4 :=
  abelian_live H (commuting_leaf t)
    (four_mem (fun j => mem_algebraSpan (mem_first_stratum e (i.comp E.subtype) ⟨_,h j⟩)))
    (four_ne (l.map' i (LinearMap.ker_eq_bot.mpr H.injective)))

theorem seven_live [FiniteDimensional ℝ E] (H : Stratified e D i c)
    (l : LinearIndependent ℝ p₀) (h : ∀ j, p₀ j ∈ E) (v : finrank ℝ E = 6)
    (a : finrank ℝ (stratum e (i.comp E.subtype) 1) ≤ 1) (b : stratum e (i.comp E.subtype) 2 = ⊥)
    (g : u ∈ stratum e (i.comp E.subtype) 1) (k : u ≠ 0) :
    seven (i ∘ p₀) u ∈ cyclesOn H (leafSpace e i E) 7 ∧
    seven (i ∘ p₀) u ∉ boundsOn H (leafSpace e i E) 7 := by
  have y := l.comp order injective
  obtain ⟨m,n⟩ := top_live H E (with_second H y (stratum_restrict e i E _ g) k)
    (second_basis H y (fun j => h _) v a b g k)
  rw [top]
  refine ⟨Submodule.smul_mem _ _ m,fun w => n ?_⟩
  exact (Submodule.smul_mem_iff _ (by norm_num : (-6:ℝ) ≠ 0)).mp w

end Bivector

end QINilpotent.PaperII.Higher
