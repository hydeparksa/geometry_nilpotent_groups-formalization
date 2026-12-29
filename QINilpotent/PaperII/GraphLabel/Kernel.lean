module

public import QINilpotent.PaperII.GraphLabel.Omit

/-! The quotient of a graph by one basis direction and its possible
images. The graph kernel condition says that the quotient remembers
the entire linear map. -/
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

noncomputable def values (X : Submodule ℝ (W →L[ℝ] S)) (w : W) : Submodule ℝ S :=
  X.map (ContinuousLinearMap.apply ℝ S w).toLinearMap

def Kernel (X : Submodule ℝ (W →L[ℝ] S)) (w : W) : Prop :=
  ∀ D ∈ X, (∀ z, D z ∈ values X w) → D = 0

noncomputable def reduce (X : Submodule ℝ (W →L[ℝ] S)) (w : W) : S →L[ℝ] S :=
  (values X w)ᗮ.starProjection

omit [FiniteDimensional ℝ W] in
theorem reduce_zero : reduce X w y = 0 ↔ y ∈ values X w := by
  rw [reduce,Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal]

omit [FiniteDimensional ℝ W] in
theorem reduce_at (m : D ∈ X) (w : W) : reduce X w (D w) = 0 :=
  reduce_zero.mpr ⟨D,m,rfl⟩

theorem reduce_drop (m : D ∈ X) (u : Basis (Fin (d+1)) ℝ W) (i) (w) :
    reduce X (u i) (D (drop u i w)) = reduce X (u i) (D w) := by
  rw [drop_apply,map_sub,map_smul,map_sub,map_smul,reduce_at m,smul_zero,sub_zero]

omit [FiniteDimensional ℝ W] in
theorem Kernel.unique (t : Kernel X w) (a : D ∈ X) (b : F ∈ X)
    (h : ∀ z, reduce X w (D z) = reduce X w (F z)) : D = F := by
  apply sub_eq_zero.mp
  apply t _ (X.sub_mem a b)
  intro z
  rw [← reduce_zero,_root_.sub_apply,map_sub,h,sub_self]

noncomputable def equation (X : Submodule ℝ (W →L[ℝ] S)) (w : W) (D : W →L[ℝ] S) :
    W × S →L[ℝ] S := ContinuousLinearMap.snd ℝ W S -
      (reduce X w).comp (D.comp (ContinuousLinearMap.fst ℝ W S))

def Matches (X : Submodule ℝ (W →L[ℝ] S)) (w : W) (K : Set (W →L[ℝ] S))
    (U : Submodule ℝ (W × S)) : Prop :=
  ∃ D ∈ K ∩ X, U ≤ (equation X w D).ker

omit [FiniteDimensional ℝ W] in
theorem equation_zero {p : W × S} :
    equation X w D p = 0 ↔ p.2 = reduce X w (D p.1) := sub_eq_zero

end QINilpotent.PaperII.GraphLabel
