module

public import QINilpotent.PaperII.PowerSum.Density

/-! Enumerate the source fibre once. The same list works
for every power sum and for the signed count of the selected piece. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

variable {G ι : Type*} {F : G → G} {r : G → ℝ} {a : G → ℂ}
    {b : ι → ℂ} {j : ι} {A S : Set G} {y : G}
open Area Crossing Complex

theorem subcount (F : G → G) (r : G → ℝ) (y : G) (s : S ⊆ A) :
    Area.count F r S y = ∑' x : preimages F A y, S.indicator (sign ∘ r) x.val := by
  rw [Area.count,Area.total,tsum_subtype,tsum_subtype,indicator_indicator]
  have e : preimages F A y ∩ S = preimages F S y := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨s h.1,h.2⟩,h.1⟩⟩
  rw [e]

theorem enumerate (r : G → ℝ) (s : S ⊆ A) (f : (preimages F A y).Finite)
    (d : ∀ i, b i = 0 ↔ i = j)
    (h : ∀ x ∈ A, F x = y → ∃ i, b i = a x ∧ (x ∈ S ↔ b i = 0)) :
    Matches b j (fun k => weight F A r (fun x => a x ^ k) y) (Area.count F r S y) := by
  classical
  let Z := preimages F A y
  let : Fintype Z := f.fintype
  let e := (Fintype.equivFin Z).symm
  choose i v w using fun x : Z => h x.val x.property.1 x.property.2
  let q : Pattern ι := ⟨Fintype.card Z,fun k =>
    (i (e k),⟨sign (r (e k).val),mem_range_self _⟩)⟩
  refine ⟨d,q,fun k => ?_,?_⟩
  · dsimp only
    rw [weight,Area.total,tsum_fintype,← e.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    change sign (r (e t).val) • a (e t).val ^ k = b (i (e t)) ^ k * ↑(sign (r (e t).val))
    rw [v,real_smul,mul_comm]
  rw [subcount F r y s,tsum_fintype,← e.sum_comp,ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (↑(S.indicator (sign ∘ r) (e t).val) : ℂ) =
    if b (i (e t)) = 0 then ↑(sign (r (e t).val)) else 0
  by_cases u : (e t).val ∈ S
  · rw [indicator_of_mem u,ite_eq_left ((w _).mp u)]
    rfl
  rw [indicator_of_notMem u,ite_eq_right (mt (w _).mpr u),ofReal_zero]

end QINilpotent.PaperII.PowerSum
