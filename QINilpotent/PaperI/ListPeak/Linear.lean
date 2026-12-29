module

public import QINilpotent.PaperI.ListPeak.Event

/-! Linearising a finite maximum against a nonnegative vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {f g : ι → Hilbert μ} {s : Finset ι}

theorem inner_nonnegative (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ ⟪x,y⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx,(Lp.coeFn_nonneg _).mpr hy] with ω a b
  exact mul_nonneg b a

theorem inner_mono (hx : 0 ≤ x) (hy : y ≤ z) : ⟪x,y⟫ ≤ ⟪x,z⟫ := by
  have b := inner_nonnegative hx (sub_nonneg.mpr hy)
  rwa [inner_sub_right,sub_nonneg] at b

theorem norm_mono (hx : 0 ≤ x) (hy : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  apply norm_le_norm_of_abs_le_abs
  rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans hy)]

theorem norm_abs_eq (x : Hilbert μ) : ‖|x|‖ = ‖x‖ :=
  le_antisymm (norm_le_norm_of_abs_le_abs (abs_abs _).le)
    (norm_le_norm_of_abs_le_abs (abs_abs _).ge)

theorem split_sup (hz : 0 ≤ z) (x y : Hilbert μ) :
    ∃ a b : Hilbert μ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = z ∧ ⟪z,x ⊔ y⟫ = ⟪a,x⟫ + ⟪b,y⟫ := by
  let A := {ω | x ω < y ω}
  have hA : NullMeasurableSet A μ := nullMeasurableSet_lt
    (Lp.memLp x).aestronglyMeasurable.aemeasurable (Lp.memLp y).aestronglyMeasurable.aemeasurable
  refine ⟨_,_,event_nonneg hA.compl hz,event_nonneg hA hz,split_event hA z,?_⟩
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sup x y,event_ae hA z,event_ae hA.compl z] with ω e u v
  rw [e,Pi.sup_apply,u,v]
  by_cases h : x ω < y ω
  · simp [A,h,h.le]
  · simp [A,h,le_of_not_gt h]

theorem linearise (s : Finset ι) (f : ι → Hilbert μ) (hz : 0 ≤ z) :
    ∃ g : ι → Hilbert μ, (∀ i ∈ s, 0 ≤ g i) ∧ (∑ i ∈ s, g i) ≤ z ∧
      ⟪z,peak s f⟫ = ∑ i ∈ s, ⟪g i,f i⟫ := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨0,by simp,by simpa using hz,by simp⟩
  | insert i s hi ih =>
    obtain ⟨a,b,ha,hb,e,l⟩ := split_sup hz (f i) (peak s f)
    obtain ⟨g,n,k,r⟩ := ih hb
    let u j := if j = i then a else g j
    have same (j : ι) (hj : j ∈ s) : u j = g j := ite_eq_right (by rintro rfl; contradiction)
    have ui : u i = a := ite_eq_left rfl
    refine ⟨u,fun j hj => ?_,?_,?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|e
      · rwa [ui]
      · rw [same _ e]
        exact n _ e
    · rw [Finset.sum_insert hi,ui,Finset.sum_congr rfl same,← e]
      exact add_le_add le_rfl k
    · rw [peak_insert hi,l,r,Finset.sum_insert hi,ui]
      exact congrArg (⟪a,f i⟫ + ·) (Finset.sum_congr rfl fun j hj => by rw [same j hj])

end QINilpotent.PaperI.Transfer
