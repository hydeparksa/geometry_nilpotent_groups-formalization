module

public import QINilpotent.PaperI.ExteriorWeight.Pair

/-! Only derivatives of the increment have a change-of-list identity.
The mixed term retains this identity under the scale-dependent coefficient. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} {hp : Continuous p}
    {law : smoothLaw e} {law' : smoothLaw d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSpace H] {ν : Measure G} {η : Measure H}
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Family d μ} {v : Family e μ}
    {X Y : M} {P Q : L} {t N k : ℕ} {a b : ℝ} {f : ℕ → ℝ}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem aligned_sum {α : Type*} (s : Finset α) {u : α → Family d μ} {v : α → Family e μ}
    (h : ∀ i, Aligned hp law η ν σ S (u i) (v i)) :
    Aligned hp law η ν σ S (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx]; exact (h x).add ih

variable [BorelSpace H] [IsHaarMeasure η] [IsMulRightInvariant η]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : E →ₗ[ℝ] M} {δ : Dilations H} {c : ℕ} {T : Stratified d δ i c}
    {j : F →ₗ[ℝ] L} {ε : Dilations G} {m : ℕ} {R : Stratified e ε j m}

def Link (T : Stratified d δ i c) (R : Stratified e ε j m) (hp : Continuous p)
    (η : Measure H) (ν : Measure G) (σ : DyadicLaw G) (S : Action G (Hilbert μ))
    (u : Family d μ) (v : Family e μ) : Prop :=
  ∀ x, Aligned hp (stratifiedLaw R) η ν σ S (D (stratifiedLaw T) x u)
    (D (stratifiedLaw R) (d.logHom e p hp x) v)

namespace Link

variable (h : Link T R hp η ν σ S u v)
    (hx : d.logHom e p hp X = P) (hy : d.logHom e p hp Y = Q)
include h hx

theorem pure (k : ℕ) :
    Aligned hp (stratifiedLaw R) η ν σ S ((D (stratifiedLaw T) X ^ (k+1)) u)
      ((D (stratifiedLaw R) P ^ (k+1)) v) := by
  have a := (h X).power (stratifiedLaw T) X k
  rw [hx] at a
  rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
  exact a

include hy

theorem lower (N : ℕ) (f : ℕ → ℝ) :
    Aligned hp (stratifiedLaw R) η ν σ S (correction T X (fun l => (d.ad X ^ l) Y) N 0 f u)
      (correction R P (fun l => (e.ad P ^ l) Q) N 0 f v) := by
  have eq (l : ℕ) : d.logHom e p hp ((d.ad X ^ l) Y) = (e.ad P ^ l) Q := by
    induction l with
    | zero => rw [pow_zero,pow_zero]; exact hy
    | succ l ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
        ExpChart.logHom_ad T.smooth R.smooth,hx,ih]
  apply aligned_sum
  intro l
  have a := (h ((d.ad X ^ l) Y)).power (stratifiedLaw T) X (0+(N-l))
  rw [eq,hx] at a
  exact a.smul (fun _ => f l)

theorem mixed (k N : ℕ) (b : ℝ) (f : ℕ → ℝ) :
    Aligned hp (stratifiedLaw R) η ν σ S
      (((D (stratifiedLaw T) X) ^ (0+(k+1+N))) u -
        atHeight (3-b) (correction T X (fun l => (d.ad X ^ l) Y) N 0 f u))
      (((D (stratifiedLaw R) P) ^ (0+(k+1+N))) v -
        atHeight (3-b) (correction R P (fun l => (e.ad P ^ l) Q) N 0 f v)) := by
  rw [sub_eq_add_neg _ (atHeight _ _),sub_eq_add_neg _ (atHeight _ _),Nat.zero_add,show k+1+N=k+N+1 by omega,
    ← neg_one_smul ℝ (atHeight _ _),← neg_one_smul ℝ (atHeight _ _)]
  exact (h.pure hx (k+N)).add (((h.lower hx hy N f).smul
    (fun n => ((2^n:ℝ)^(3-b))⁻¹)).smul (fun _ => -1))

end Link

end Exterior

end QINilpotent.PaperI
