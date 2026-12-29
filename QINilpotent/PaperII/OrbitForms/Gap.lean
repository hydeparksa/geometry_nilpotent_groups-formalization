module

public import QINilpotent.PaperII.OrbitForms.Visible

/-! A gap of two in projected rank kills both sets of minors,
in degrees n−1 for the leaf argument and n for comparison at infinity. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : E → ℝ} {k l : ℝ≥0} {x : E} {d : ℕ} {w : Fin d → E}
    {f : E → V} {F : ℕ → E → V} {U : Filter ℕ} {α β : Form V d}
variable {a : E → ℝ} {v : Fin (d+1) → E} {G : Subgroup (V ≃ₗ[ℝ] V)}
    {R S : Submodule ℝ V} {A : V →L[ℝ] V}
variable {L : E →L[ℝ] V}
variable {n : ℕ} {ι : Type*} {P : ι → Submodule ℝ V} {i j : ι}

def Gap (n : ℕ) (G : Subgroup (V ≃ₗ[ℝ] V)) (R S : Submodule ℝ V) : Prop :=
  ∀ A ∈ principal G,
    finrank ℝ ((push A S).map R.orthogonalProjectionOnto.toLinearMap) + 2 ≤ n

def Separated (n : ℕ) (G : Subgroup (V ≃ₗ[ℝ] V)) (P : ι → Submodule ℝ V) : Prop :=
  ∀ i j, i ≠ j → Gap n G (P i) (P j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Gap.rank (h : Gap n G R S) (t : Carries G S L) (a : A ∈ principal G) :
    finrank ℝ (LinearMap.range ((R.orthogonalProjectionOnto.comp A).comp L).toLinearMap) + 2 ≤ n := by
  obtain ⟨B,m,q⟩ := t
  refine le_trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) 2) (h (A*B) (principal_mul a m))
  rintro _ ⟨x,rfl⟩
  rw [push_mul]
  exact ⟨A (L x),⟨L x,q x,rfl⟩,rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Gap.hidden (h : Gap (finrank ℝ E) G R S) (t : Carries G S L) :
    ¬ Visible G R L := by
  rintro ⟨A,a,j⟩
  have b := h.rank t a
  rw [LinearMap.finrank_range_of_inj j] at b
  omega

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem small_rank {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {D : E →L[ℝ] W} (h : finrank ℝ D.toLinearMap.range < d)
    (β : Form W d) (w : Fin d → E) : β (D ∘ w) = 0 := by
  apply β.toAlternatingMap.map_linearDependent
  intro l
  have q : LinearIndependent ℝ (D.toLinearMap.rangeRestrict ∘ w) :=
    LinearIndependent.of_comp D.toLinearMap.range.subtype l
  exact h.not_ge (by simpa using q.fintype_card_le_finrank)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Gap.zero (h : Gap n G R S) (t : Carries G S L)
    (a : A ∈ principal G) (r : n ≤ d+1) (β : Form R d) (w : Fin d → E) :
    β.compContinuousLinearMap (R.orthogonalProjectionOnto.comp A) (L ∘ w) = 0 :=
  small_rank (D := (R.orthogonalProjectionOnto.comp A).comp L)
    (by have := h.rank t a; omega) β w

end QINilpotent.PaperII.OrbitForms
