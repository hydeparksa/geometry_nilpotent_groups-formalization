module

public import QINilpotent.PaperII.Assignment.Retraction
public import QINilpotent.PaperII.Graph.Conclusion

/-! Individual assignments give a single permutation on a common conull set. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set Filter MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open Assignment Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {B : G ≃ G} {k l : ℝ≥0}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V}

def Permuted (P : Horizontal e D V) (μ : Measure G) (B : G ≃ G)
    (R : ι → Submodule ℝ V) : Prop :=
  ∃ σ : Equiv.Perm ι, ∀ᵐ x ∂μ, ∀ b, blockAt P B x b → ∀ j, (R j).map b = R (σ j)

theorem permuted (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (inj : Function.Injective R)
    (t : ∀ j, ∃ d, constantAssignment H.horizontal μ B (R j) (R d)) :
    Permuted H.horizontal μ B R := by
  choose σ hs using t
  have a : ∀ᵐ x ∂μ, ∀ j b, blockAt H.horizontal B x b → (R j).map b = R (σ j) :=
    ae_all_iff.mpr hs
  obtain ⟨x,⟨b,hb⟩,eq⟩ := ((H.ae_block μ hf).and a).exists
  have u : Function.Injective σ := by
    intro p q e
    apply inj
    apply Submodule.map_injective_of_injective (H.block_equiv hf hi hb).1.1
    rw [eq p b hb,eq q b hb,e]
  refine ⟨Equiv.ofBijective σ ⟨u,Finite.surjective_of_injective u⟩,?_⟩
  filter_upwards [a] with y hy using fun f h j => hy j f h

theorem inverse_permuted (hf : LipschitzWith k B) (inj : Function.Injective R)
    (t : ∀ j, ∃ d, constantAssignment H.horizontal μ B (R d) (R j)) :
    Permuted H.horizontal μ B R := by
  choose σ hs using t
  have a : ∀ᵐ x ∂μ, ∀ j b, blockAt H.horizontal B x b → (R (σ j)).map b = R j :=
    ae_all_iff.mpr hs
  obtain ⟨x,⟨b,hb⟩,eq⟩ := ((H.ae_block μ hf).and a).exists
  have u : Function.Injective σ := by
    intro p q e
    apply inj
    rw [← eq p b hb,← eq q b hb,e]
  let d := Equiv.ofBijective σ ⟨u,Finite.surjective_of_injective u⟩
  refine ⟨d.symm,?_⟩
  filter_upwards [a] with y hy
  intro f h j
  have z : σ (d.symm j) = j := d.apply_symm_apply j
  simpa only [z] using hy (d.symm j) f h

end QINilpotent.PaperII.Audit
