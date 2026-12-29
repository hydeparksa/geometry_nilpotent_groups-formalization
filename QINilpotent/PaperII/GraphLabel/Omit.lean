module

public import QINilpotent.PaperII.LocalWeights.Conclusion

/-! Delete a basis direction. Every form of degree one below the
dimension is the sum of its pullbacks by these coordinate projections. -/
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

noncomputable def drop (u : Basis (Fin (d+1)) ℝ W) (i : Fin (d+1)) : W →L[ℝ] W :=
  ContinuousLinearMap.id ℝ W - (dual u i).smulRight (u i)

theorem drop_apply (u : Basis (Fin (d+1)) ℝ W) (i) (w : W) :
    drop u i w = w - (dual u i w) • u i := rfl

theorem drop_self (u : Basis (Fin (d+1)) ℝ W) (i) : drop u i (u i) = 0 := by
  simp [drop_apply,dual]

theorem drop_other (u : Basis (Fin (d+1)) ℝ W) (h : i ≠ j) : drop u i (u j) = u j := by
  simp [drop_apply,dual,h.symm]

theorem split (u : Basis (Fin (d+1)) ℝ W) (α : Form W d) :
    ∑ i, α.compContinuousLinearMap (drop u i) = α := by
  apply Forms.coordinates_injective u d
  rw [map_sum]
  funext t
  rw [Finset.sum_apply]
  change ∑ i, α (drop u i ∘ (u ∘ t)) = α (u ∘ t)
  by_cases q : Function.Injective t
  · let s := Finset.univ.image t
    have e (i) : α (drop u i ∘ (u ∘ t)) =
        if i ∉ s then α (u ∘ t) else 0 := by
      split_ifs with m
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp m
        exact α.map_coord_zero z (drop_self u _)
      congr 1
      exact funext fun j => drop_other u (fun a =>
        m (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,a.symm⟩))
    simp_rw [e]
    have b : Finset.univ.filter (fun i : Fin (d+1) => i ∉ s) = sᶜ := by ext; simp
    rw [← Finset.sum_filter,b,Finset.sum_const,Finset.card_compl]
    simp [s,Finset.card_image_of_injective _ q]
  rw [α.map_eq_zero_of_not_injective _ (fun h => q h.of_comp)]
  exact Finset.sum_eq_zero fun i _ =>
    α.map_eq_zero_of_not_injective _ (fun h => q h.of_comp.of_comp)

end QINilpotent.PaperII.GraphLabel
