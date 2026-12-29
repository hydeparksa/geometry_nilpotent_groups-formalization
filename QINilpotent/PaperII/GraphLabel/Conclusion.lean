module

public import QINilpotent.PaperII.GraphLabel.Weighted

/-! The graph kernel condition gives the weighted leaf law in all
coordinate directions. Hence a countable set of graphs suffices
on each transverse leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.GraphLabel
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms

variable {W S : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {d : ℕ} {u : Basis (Fin (d+1)) ℝ W} {i j : Fin (d+1)}
    {D F : W →L[ℝ] S} {X : Submodule ℝ (W →L[ℝ] S)} {K : Set (W →L[ℝ] S)}
    {w z : W} {y : S}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {h : E → W} {g : E → S} {k l : ℝ≥0} {x : E} {A : E →L[ℝ] W} {B : E →L[ℝ] S}

theorem Valid.law (t : Valid μ X h g) (p : LipschitzWith k h) (q : LipschitzWith l g)
    (n : finrank ℝ E = d+1) (f : ∀ i, Kernel X (u i)) (c : IsCompact K) :
    ClosedOn μ h d (label h g ⁻¹' K) := by
  have e : finrank ℝ E = finrank ℝ W := by rw [finrank_eq_card_basis u,Fintype.card_fin,n]
  have b := LocalWeights.restrict (one (E := E)) (event h g e c)
  intro α
  apply (mem_closed p b).mp
  rw [← split u α]
  exact Submodule.sum_mem _ (fun i _ => (mem_closed p b).mpr (single p q n t (f i) c α))

theorem Valid.countable (t : Valid μ X h g) (p : LipschitzWith k h) (q : LipschitzWith l g)
    (n : finrank ℝ E = d+1) (f : ∀ i, Kernel X (u i)) :
    ∃ Z : Set (W →L[ℝ] S), Z.Countable ∧ ∀ᵐ x ∂μ, label h g x ∈ Z := by
  have e : finrank ℝ E = finrank ℝ W := by rw [finrank_eq_card_basis u,Fintype.card_fin,n]
  exact LocalWeights.conclusion p (finBasisOfFinrankEq ℝ E n) u
    (t.mono fun _ a => a.1.1) (fun _ => event h g e) (fun _ => t.law p q n f)

theorem Valid.singleton (t : Valid μ X h g) (p : LipschitzWith k h) (q : LipschitzWith l g)
    (n : finrank ℝ E = d+1) (f : ∀ i, Kernel X (u i)) (D : W →L[ℝ] S) :
    ClosedOn μ h d {z | label h g z = D} :=
  t.law p q n f (K := {D}) isCompact_singleton

end QINilpotent.PaperII.GraphLabel
