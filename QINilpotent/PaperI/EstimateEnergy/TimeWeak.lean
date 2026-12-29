module

public import QINilpotent.PaperI.EstimateEnergy.Time
public import QINilpotent.PaperI.CutTwist.Constant
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Testing a time increment against a smoothed vector

Move the time translation from the derivative of the orbit to the test vector.
After integration by parts a spatial derivative falls on this translated test
vector. No commutation of time and space is required.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set Cuts
open scoped RealInnerProductSpace

universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L} {f y v : E} {ι : Type*} {I : Finset ι}
    {X : ι → L} {x xx : ι → E}

/-- A differentiable vector has a Lipschitz orbit on a one-parameter subgroup. -/
theorem orbit_lipschitz (hy : S.HasD e Y f y) (s : ℝ) :
    ‖S.T (e.exp (s • Y)) f - f‖ ≤ ‖y‖ * |s| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hy.line z).hasDerivWithinAt)
    (fun z _ => (S.norm (e.exp (z • Y)) y).le) (mem_univ 0) (mem_univ s)
  simpa only [zero_smul,e.zero,S.one,sub_zero,Real.norm_eq_abs] using h

/-- At each time, pair the derivative `y` with a translated test vector `v`.
The heat operator contributes `y + ∑ i ∈ I, xx i`, where `xx i` is the
second derivative in spatial direction `X i`. -/
theorem pairing_le {K : ℝ} (hv : ‖v‖ ≤ K)
    (hxx : ∀ i ∈ I, S.HasD e (X i) (x i) (xx i))
    (test : ∀ i ∈ I, ∃ p, S.HasD e (X i) v p ∧ ‖p‖ ≤ K) (y : E) :
    |⟪y,v⟫| ≤ (‖y + ∑ i ∈ I, xx i‖ + ∑ i ∈ I, ‖x i‖) * K := by
  have b : |⟪∑ i ∈ I, xx i,v⟫| ≤ (∑ i ∈ I, ‖x i‖) * K := by
    rw [sum_inner,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    obtain ⟨p,hp,h⟩ := test i hi
    rw [(hxx i hi).skew hp,abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have a := (abs_real_inner_le_norm (y + ∑ i ∈ I, xx i) v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [add_mul]
  refine le_trans ?_ (add_le_add a b)
  rw [inner_add_left]
  simpa only [add_sub_cancel_right] using
    abs_sub (⟪y,v⟫ + ⟪∑ i ∈ I, xx i,v⟫) ⟪∑ i ∈ I, xx i,v⟫

/-- The order `t^(2*a)` in time absorbs loss of order `t^(-a)` on the test. -/
theorem weak_time {s t C : ℝ} {a : ℕ} (ha : 0 < a) (ht : t ∈ Ioc (0:ℝ) 1)
    (hy : S.HasD e Y f y) (hxx : ∀ i ∈ I, S.HasD e (X i) (x i) (xx i))
    (hv : ‖v‖ ≤ C) (test : ∀ z : ℝ, |z| ≤ t^(a*2) → ∀ i ∈ I, ∃ p,
      S.HasD e (X i) (S.T (e.exp (z • Y))⁻¹ v) p ∧ ‖p‖ ≤ C/t^a)
    (hs : |s| ≤ t^(a*2)) :
    |⟪S.T (e.exp (s • Y)) f-f,v⟫| ≤
      ((‖y + ∑ i ∈ I, xx i‖ + ∑ i ∈ I, ‖x i‖) * C)*t := by
  let M := ‖y + ∑ i ∈ I, xx i‖ + ∑ i ∈ I, ‖x i‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hC := (norm_nonneg _).trans hv
  have ht' := ht.1
  have ha' := pow_le_of_le_one ht'.le ht.2 ha.ne'
  have hv' : ‖v‖ ≤ C/t^a :=
    hv.trans (le_div_self hC (pow_pos ht' _) (ha'.trans ht.2))
  have bound (z : ℝ) (hz : z ∈ Icc (-(t^(a*2))) (t^(a*2))) :
      ‖⟪S.T (e.exp (z • Y)) y,v⟫‖ ≤ M * (C/t^a) := by
    rw [Real.norm_eq_abs,real_inner_comm,S.adj,real_inner_comm]
    exact pairing_le ((S.norm _ _).le.trans hv') hxx (test z (abs_le.mpr hz)) y
  have deriv (z : ℝ) :
      HasDerivAt (fun r : ℝ => ⟪S.T (e.exp (r • Y)) f,v⟫) ⟪S.T (e.exp (z • Y)) y,v⟫ z := by
    simpa only [inner_zero_right,zero_add] using (hy.line z).inner ℝ (hasDerivAt_const z v)
  have hz : (0:ℝ) ∈ Icc (-(t^(a*2))) (t^(a*2)) := by
    exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  have k := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (deriv z).hasDerivWithinAt) bound hz (abs_le.mp hs)
  rw [zero_smul,e.zero,S.one,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,← inner_sub_left] at k
  calc
    _ ≤ _ := k
    _ ≤ M*(C/t^a) * t^(a*2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = M*C * t^a := by rw [pow_mul,sq,← mul_assoc, mul_assoc M,div_mul_cancel₀ _ (by positivity)]
    _ ≤ M*C * t := mul_le_mul_of_nonneg_left ha' (by positivity)

/-- The time estimate from the heat operator and one spatial derivative
of the translated tests. The norm of the time derivative by itself does
not occur in the bound. Both the test and the time increment vary with
the radius. -/
theorem time_from_heat {s t B C N c : ℝ} {a : ℕ} (ha : 0 < a)
    (hy : S.HasD e Y f y) (hxx : ∀ i ∈ I, S.HasD e (X i) (x i) (xx i))
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hc : c ∈ Ioc (0:ℝ) 1) (small : 2*N*√c < 1)
    (tests : ∀ r ∈ Ioc (0:ℝ) 1, ∃ v : E, ‖v‖ ≤ C ∧
      ‖f-v‖ ≤ B*r + N*oscillation (fun z => S.T (e.exp (z • Y)) f) f (a*2) (c*r) ∧
      ∀ z : ℝ, |z| ≤ r^(a*2) → ∀ i ∈ I, ∃ p,
        S.HasD e (X i) (S.T (e.exp (z • Y))⁻¹ v) p ∧ ‖p‖ ≤ C/r^a)
    (ht : t ∈ Ioc (0:ℝ) 1) (hs : |s| ≤ t^(a*2)) :
    ‖S.T (e.exp (s • Y)) f - f‖ ≤
      ((√(2*((‖y + ∑ i ∈ I, xx i‖ + ∑ i ∈ I, ‖x i‖)*C))+2*B)/(1-2*N*√c))*√t := by
  refine time_estimate (Nat.mul_pos ha (by decide)) (norm_nonneg y) (by positivity)
    hB hN hc small (fun z => S.norm (e.exp (z • Y)) f) (fun z _ => orbit_lipschitz hy z) ?_ ht hs
  intro r hr z hz
  obtain ⟨v,hv,he,test⟩ := tests r hr
  exact ⟨v,(neg_le_abs _).trans (weak_time ha hr hy hxx hv test hz),he⟩

end QINilpotent.PaperI.Estimates.Heat.Energy
