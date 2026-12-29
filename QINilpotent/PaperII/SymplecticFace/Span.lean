module

public import QINilpotent.PaperII.SymplecticFace.Basis

/-! The six lines span the entire face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}
    {z : V} {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six M D μ α β γ x P Q R)
include d

theorem in_piece (j : Fin 6) : vectors x P Q R j ∈ piece μ {α,β,γ} := by
  let J := ({α,β,γ} : Set _)
  have p := preserves (μ := μ) (AddSubmonoid.subset_closure (show α ∈ J by simp [J])) d.one.1
  have q := preserves (μ := μ) (AddSubmonoid.subset_closure (show β ∈ J by simp [J])) d.two.1
  have r := preserves (μ := μ) (AddSubmonoid.subset_closure (show γ ∈ J by simp [J])) d.three.1
  have h := start_le μ J d.frame.top
  have l := p _ h
  have v := q _ l
  have w := r _ v
  have g := q _ w
  fin_cases j
  · exact h
  · exact l
  · exact v
  · exact w
  · exact g
  exact p _ g

theorem span : piece μ {α,β,γ} = Submodule.span ℝ (Set.range (vectors x P Q R)) := by
  let E := Submodule.span ℝ (Set.range (vectors x P Q R))
  have m (j) : vectors x P Q R j ∈ E := Submodule.subset_span (mem_range_self j)
  have z := E.zero_mem
  refine le_antisymm (d.frame.minimal_by_lines d.path.subset (m 0) ?_) ?_
  · rintro δ (rfl|rfl|rfl)
    · refine ⟨_,d.one,Frame.stable_span ?_⟩
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact m 1
      · exact (d.turn0.2).symm ▸ z
      · exact (d.Pdown2).symm ▸ z
      · exact (d.Pdown3).symm ▸ z
      · exact m 5
      · exact (d.turn4.2).symm ▸ z
    · refine ⟨_,d.two,Frame.stable_span ?_⟩
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact (d.Qdown0).symm ▸ z
      · exact m 2
      · exact (d.turn1.2).symm ▸ z
      · exact m 4
      · exact (d.turn3.2).symm ▸ z
      · exact (d.Qdown5).symm ▸ z
    · refine ⟨_,d.three,Frame.stable_span ?_⟩
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact (d.Rdown0).symm ▸ z
      · exact (d.Rdown1).symm ▸ z
      · exact m 3
      · exact (d.turn2.2).symm ▸ z
      · exact (d.Rdown4).symm ▸ z
      · exact (d.Rdown5).symm ▸ z
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact d.in_piece j

theorem rank : finrank ℝ (piece μ {α,β,γ}) = 6 := by
  rw [d.span,finrank_span_eq_card d.independent,Fintype.card_fin]

end Six

end QINilpotent.PaperII.Higher
