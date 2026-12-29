module

public import QINilpotent.PaperII.LinearLaw.Conclusion

/-! The distinguished representative for mult:projection can be chosen in any component of the full orbit. It suffices that two distinct graphs occur there. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set MeasureTheory NNReal MatrixGroup GraphLimit OrbitForms Reduction Variation Orbit
open MeasureTheory.Measure (IsHaarMeasure)

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {B : G ≃ G} [LocallyCompactSpace G] [IsIsometricSMul G G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {ι κ : Type*} [Countable ι] [Fintype κ]
    {P : ι → Submodule ℝ V} {R U S : Submodule ℝ V}
    {X : Submodule ℝ (U →L[ℝ] S)} {b : Basis κ ℝ U}

theorem projection (r : Reduced H μ B) (t : Graph.Flat e i R.subtypeL)
    (n : 2 ≤ finrank ℝ R) (p : Separated (finrank ℝ R) (fullGroup H.horizontal) P)
    (q : Cover (fullGroup H.horizontal) R P)
    (rep : ∃ A ∈ operators (fullGroup H.horizontal), push A R = U)
    (z : U ≤ Sᗮ) (g : Charts (fullGroup H.horizontal) X)
    (w : ∀ j, GraphLabel.Kernel X (b j)) (two : ∃ D E : U →L[ℝ] S, D ≠ E) :
    False := by
  obtain ⟨A,h,eq⟩ := rep
  have dim : finrank ℝ U = finrank ℝ R := eq ▸ push_finrank h R
  rw [← dim] at n p
  have s : S ≠ ⊥ := by
    intro hs
    obtain ⟨D,E,ne⟩ := two
    apply ne
    ext x
    have a := (D x).property
    have b := (E x).property
    exact (show (D x).val = 0 from hs.le a).trans (show (E x).val = 0 from hs.le b).symm
  have flat : Graph.Flat e i U.subtypeL := by
    intro x y
    have u : x.val ∈ push A R := eq.symm ▸ x.property
    have v : y.val ∈ push A R := eq.symm ▸ y.property
    obtain ⟨a,ma,ha⟩ := u
    obtain ⟨d,md,hd⟩ := v
    change e.ad (i x.val) (i y.val) = 0
    rw [← ha,← hd]
    exact Graph.commute_image h (t ⟨a,ma⟩ ⟨d,md⟩)
  have cover : Cover (fullGroup H.horizontal) U P := by
    intro M hm
    rw [← eq,← push_mul]
    apply q
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨m,hm,rfl⟩ := hm
    exact ⟨m*a,(fullGroup H.horizontal).mul_mem hm ha,rfl⟩
  have d := finrank_eq_card_basis b
  rw [d] at n
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card κ ≠ 0 by omega)
  let f := Fintype.equivFinOfCardEq hm
  exact LinearLaw.mult_projection (b := b.reindex f) r flat (d.symm ▸ n) p cover z s g
    (by intro j; simpa using w (f.symm j))

end QINilpotent.PaperII.Audit
