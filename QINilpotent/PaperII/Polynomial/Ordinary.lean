module

public import QINilpotent.PaperII.Polynomial.Euler

/-! Polynomiality on connected open sets for ordinary derivatives.
Induct on the bound for derivative words. A polynomial primitive
removes the Euler derivative. Commutation then forces every first
derivative of the remainder to vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

open FiniteType

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
    {p : L → ℂ} {n : ℕ} {F : Functional e Ω}

omit [FiniteDimensional ℝ L] in
theorem Represents.sum {ι : Type*} (s : Finset ι) {H : ι → Functional e Ω} {q : ι → L → ℂ}
    (h : ∀ i ∈ s, Represents ν (H i) (q i)) :
    Represents ν (∑ i ∈ s, H i) (fun x => ∑ i ∈ s, q i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem Represents.euler (h : Represents ν F p) : Represents ν (euler e Ω F) (radial p) := by
  have eq : radial p = fun x => ∑ j, axis L j x • direction (finBasis ℝ L j) p x := by
    funext x
    have m := congrArg (fderiv ℝ p x) (axis_sum x)
    rw [_root_.map_sum] at m
    simp only [map_smul] at m
    exact m.symm
  rw [eq,euler_apply]
  exact Represents.sum _ (fun j _ => (h.partial _).times (axis L j).contDiff)

theorem euler_primitive (h : ∀ j, ∃ p, Poly n p ∧
    Represents ν (weakOrd e Ω (finBasis ℝ L j) F) p) :
    ∃ q, Poly (n+1) q ∧ ∃ Q : Functional e Ω, Represents ν Q q ∧ euler e Ω Q = euler e Ω F := by
  choose p hp h using h
  have ex (j) := (hp j).radial_primitive ((finBasis ℝ L).coord j)
  choose q hq eq using ex
  have sm (j) := (hq j).smooth
  let Q (j) : Functional e Ω := density ν (sm j).continuous
  have represents (j) : Represents ν (Q j) (q j) := ⟨sm j,fun _ => rfl⟩
  refine ⟨_,Poly.sum Finset.univ (fun j _ => hq j),_,Represents.sum Finset.univ
    (fun j _ => represents j),?_⟩
  rw [_root_.map_sum,euler_apply F]
  apply Finset.sum_congr rfl
  intro j _
  apply LinearMap.ext
  intro φ
  rw [(represents j).euler.2,((h j).times (axis L j).contDiff).2]
  simp only [eq]
  rfl

theorem constant_of_euler (ν : Measure L) [IsAddHaarMeasure ν]
    (ho : IsOpen Ω) (hc : IsConnected Ω) (h : killed (weakOrd e Ω) (n+1) F)
    (he : euler e Ω F = 0) : ∃ c : ℂ, Represents ν F (fun _ => c) := by
  apply constant_of_weakOrd ν ho hc
  intro v
  apply euler_negative (h.step v) zero_lt_one
  rw [one_smul,add_comm,← weakOrd_euler,he,map_zero]

theorem polynomial_ordinary (ν : Measure L) [IsAddHaarMeasure ν]
    (ho : IsOpen Ω) (hc : IsConnected Ω) (h : killed (weakOrd e Ω) n F) :
    ∃ p, Poly n p ∧ Represents ν F p := by
  induction n generalizing F with
  | zero =>
    rw [h.eq_zero]
    exact ⟨_,.zero _,.zero⟩
  | succ n ih =>
    obtain ⟨q,hq,Q,rep,eq⟩ := euler_primitive (fun j => ih (h.step (finBasis ℝ L j)))
    have he : euler e Ω (F - Q) = 0 := by rw [map_sub,eq,sub_self]
    obtain ⟨c,hc⟩ := constant_of_euler ν ho hc (h.sub (rep.killedOrd hq)) he
    have sum := hc.add rep
    rw [sub_add_cancel] at sum
    exact ⟨_,(Poly.const n c).add hq,sum⟩

end QINilpotent.PaperII.Weak
