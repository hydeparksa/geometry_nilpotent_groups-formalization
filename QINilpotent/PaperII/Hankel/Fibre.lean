module

public import QINilpotent.PaperII.Hankel.Stationary

/-! At a regular fibre there is a projection separating all
its points. Every projection gives an upper bound on the size of
a nonvanishing minor. The signs record the oriented count. -/
@[expose] public section
namespace QINilpotent.PaperII.Hankel
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct

variable {G ι : Type*} {F : G → G} {r : G → ℝ} {a : ι → G → ℂ}
    {A S : Set G} {y : G}
open Area Crossing

def Separating (a : ι → G → ℂ) : Prop :=
  ∀ s : Set G, s.Finite → ∃ j, InjOn (a j) s

def positive (r : G → ℝ) := {x | 0 < r x}

theorem split {x : G} (m : x ∈ A) (n : r x ≠ 0) :
    2 * (↑((positive r ∩ A).indicator (sign ∘ r) x) : ℂ) = 1 + ↑(sign (r x)) := by
  rcases n.lt_or_gt with h|h
  · rw [indicator_of_notMem (show x ∉ positive r ∩ A from fun d => h.not_gt d.1),Crossing.sign_neg h]
    simp
  rw [indicator_of_mem (show x ∈ positive r ∩ A from ⟨h,m⟩),Function.comp_apply,Crossing.sign_pos h]
  norm_num

theorem profile (s : Separating a) (f : (preimages F A y).Finite)
    (n : ∀ x ∈ A, F x = y → r x ≠ 0) :
    Profile (fun j k => PowerSum.weight F A r (fun x => a j x ^ k) y)
      (Area.count F r (positive r ∩ A) y) := by
  classical
  let Z := preimages F A y
  let : Fintype Z := f.fintype
  let d := Fintype.card Z
  let e := (Fintype.equivFin Z).symm
  let u (i : Fin d) := (e i).val
  let w (i : Fin d) : ℂ := ↑(sign (r (u i)))
  have h (i : Fin d) : r (u i) ≠ 0 := n _ (e i).property.1 (e i).property.2
  have b (i : Fin d) : w i ≠ 0 := Complex.ofReal_ne_zero.mpr (mt sign_zero.mp (h i))
  have p (j : ι) : Expansion (fun k => PowerSum.weight F A r (fun x => a j x ^ k) y)
      (a j ∘ u) w := by
    intro k
    dsimp only
    rw [PowerSum.weight,Area.total,tsum_fintype,← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (real_smul).trans (mul_comm _ _)
  have v (i : Fin d) : ∃ t : ℤ, w i = t := by
    rcases (h i).lt_or_gt with q|q
    · exact ⟨-1,by simp [w,Crossing.sign_neg q]⟩
    exact ⟨1,by simp [w,Crossing.sign_pos q]⟩
  choose t g using v
  refine ⟨d,∑ i, t i,⟨fun j _ => (p j).bound,?_⟩,?_,?_⟩
  · obtain ⟨j,l⟩ := s Z f
    exact ⟨j,(p j).top (fun i k z => e.injective (Subtype.ext (l (e i).property (e k).property z))) b⟩
  · intro j
    simpa only [pow_zero,one_mul,g,Int.cast_sum] using p j 0
  rw [PowerSum.subcount F r y inter_subset_right,tsum_fintype,← e.sum_comp,ofReal_sum,
    Finset.mul_sum]
  have z (i : Fin d) := split (r := r) (A := A) (x := u i) (e i).property.1 (h i)
  simp only [u] at z
  simp_rw [z,Finset.sum_add_distrib]
  rw [Int.cast_sum]
  simp [← g,w,u,d]

end QINilpotent.PaperII.Hankel
