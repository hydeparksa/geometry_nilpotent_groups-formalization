module

public import QINilpotent.PaperI.ExteriorWeight.Mapping

/-! The long letter is a bracket of the correct weight in both three-letter lists. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {G L H W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {d : ExpChart H W} {σ : DyadicLaw H}
    {π : H →* G} {X Y : L} {P Q : W} {a b : ℝ}


inductive Layout (e : ExpChart G L) (X Y R : L) (b a : ℝ) : L → L → ℝ → ℝ → Prop
  | last (d : ℝ) (degree : d+a = 2*(a-1)) : Layout e X Y R b a (e.ad R Y) X d b
  | middle (k : ℕ) (t : ℝ) (degree : a+b*k = 2*(a-1)) :
      Layout e X Y R b a ((e.ad X ^ k) (R+t • Y)) Y a a

variable {R Z U : L} {A : W} {r s : ℝ}

theorem Layout.lift (hd : smoothLaw d) (he : smoothLaw e) (hπ : Continuous π)
    (x : Corresponds d σ π e P X b) (y : Corresponds d σ π e Q Y a)
    (z : Corresponds d σ π e A R r) (lay : Layout e X Y R b a Z U r s) :
    (∃ J, Corresponds d σ π e J Z (2*(a-1))) ∧ (∃ K, Corresponds d σ π e K U s) := by
  cases lay with
  | last r degree =>
    have h := z.ad y hd he hπ
    rw [degree] at h
    exact ⟨⟨_,h⟩,_,x⟩
  | middle k t degree =>
    have h := x.powers ((y.smul t).add hπ z) hd he hπ k
    rw [degree] at h
    exact ⟨⟨_,h⟩,_,y⟩

end Exterior

end QINilpotent.PaperI
