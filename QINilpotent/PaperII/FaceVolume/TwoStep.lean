module

public import QINilpotent.PaperII.FaceVolume.Abelian

/-! A non-zero second-layer vector completes the horizontal basis when the second layer has dimension at most one. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {p : Fin (n+1) → L} {N : Submodule ℝ L}

omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L] in
theorem two_layers (l : stratum e i 2 = ⊥) :
    algebraSpan e i ≤ i.range ⊔ stratum e i 1 := by
  apply iSup_le
  refine stratum_le (fun x => Submodule.mem_sup_left (LinearMap.mem_range_self i x)) ?_
  intro x y g
  obtain ⟨_,⟨a,rfl⟩,b,v,rfl⟩ := Submodule.mem_sup.mp g
  have t := mem_next_stratum x v
  rw [l] at t
  rw [map_add,show e.ad (i x) b = 0 from t,add_zero]
  exact Submodule.mem_sup_right (mem_next_stratum x (mem_first_stratum e i a))

omit [FiniteDimensional ℝ L] in
theorem with_second (H : Stratified e D i c) {p : Fin n → V}
    (l : LinearIndependent ℝ p) (h : u ∈ stratum e i 1) (k : u ≠ 0) :
    LinearIndependent ℝ (Fin.cons u (i ∘ p)) := by
  apply (l.map' i (LinearMap.ker_eq_bot.mpr H.injective)).finCons
  intro m
  have t : u ∈ stratum e i 0 := frame_le (p := i ∘ p)
    (fun j => mem_first_stratum e i (p j)) m
  exact k ((H.layer_eq t).symm.trans (H.layer_zero one_ne_zero h))

theorem second_basis [FiniteDimensional ℝ E] (H : Stratified e D i c) {p : Fin n → V}
    (l : LinearIndependent ℝ p) (h : ∀ j, p j ∈ E) (v : finrank ℝ E = n)
    (a : finrank ℝ (stratum e (i.comp E.subtype) 1) ≤ 1) (b : stratum e (i.comp E.subtype) 2 = ⊥)
    (g : u ∈ stratum e (i.comp E.subtype) 1) (k : u ≠ 0) :
    frame (Fin.cons u (i ∘ p)) = leafSpace e i E := by
  have ind := with_second H l (stratum_restrict e i E _ g) k
  apply Submodule.eq_of_le_of_finrank_le
  · apply frame_le
    intro j
    cases j using Fin.cases with
    | zero => exact mem_algebraSpan g
    | succ j => exact mem_algebraSpan (mem_first_stratum e (i.comp E.subtype) ⟨_,h j⟩)
  rw [frame_dimension ind]
  have z := (i.comp E.subtype).finrank_range_le
  have d := Submodule.finrank_sup_add_finrank_inf_eq (i.comp E.subtype).range
    (stratum e (i.comp E.subtype) 1)
  exact (Submodule.finrank_mono (two_layers b)).trans (by omega)

end QINilpotent.PaperII.Higher
