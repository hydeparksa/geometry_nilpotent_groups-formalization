module

public import QINilpotent.PaperI.ChoiceLimit.Theorem
public import QINilpotent.PaperI.LiftMain.Equiv

/-! Closure under linear operations and finite tuples of observations. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {F D : Space S → W}

namespace Readable

theorem map (h : Readable e F) (p : W →ₗ[ℝ] U) :
    Readable e (fun M => p (F M)) := fun l => h (l.comp p)

theorem sub (hf : Readable e F) (hg : Readable e D) :
    Readable e (fun M => F M - D M) := by
  intro l
  simp only [map_sub]
  exact (observations e S).sub_mem (hf l) (hg l)

theorem add (hf : Readable e F) (hg : Readable e D) :
    Readable e (fun M => F M + D M) := by
  intro l
  simp only [map_add]
  exact (observations e S).add_mem (hf l) (hg l)

theorem smul (t : ℝ) (hf : Readable e F) : Readable e (fun M => t • F M) := by
  intro l
  simp only [map_smul]
  exact (observations e S).smul_mem t (hf l)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Space S → W}
    (h : ∀ i ∈ s, Readable e (A i)) : Readable e (fun M => ∑ i ∈ s, A i M) := by
  intro l
  simp only [map_sum]
  have k := (observations e S).sum_mem fun i hi => h i hi l
  convert k using 1
  funext M
  rw [Finset.sum_apply]

theorem linear [FiniteDimensional ℝ U] {R : Space S → U →ₗ[ℝ] W}
    (h : ∀ u, Readable e (fun M => R M u)) : Readable e R := by
  let b := finBasis ℝ U
  have eq : (fun M => ∑ i, LinearMap.smulRightₗ (b.coord i) (R M (b i))) = R := by
    funext M
    apply LinearMap.ext
    intro u
    rw [LinearMap.sum_apply]
    change ∑ i, b.repr u i • R M (b i) = _
    simp_rw [← map_smul,← map_sum,b.sum_repr]
  exact eq ▸ sum Finset.univ (A := fun i M => LinearMap.smulRightₗ (b.coord i) (R M (b i)))
    (fun i _ => (h (b i)).map _)

theorem prod {B : Space S → U} (hf : Readable e F) (hb : Readable e B) :
    Readable e (fun M => (F M,B M)) := by
  have h := (hf.map (LinearMap.inl ℝ W U)).add (hb.map (LinearMap.inr ℝ W U))
  simpa using h

end Readable

end QINilpotent.PaperI.Choices
