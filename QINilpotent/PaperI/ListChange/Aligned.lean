module

public import QINilpotent.PaperI.ListChange.Incoming

/-! Stability of the change-of-list identity under differential operators
and scalar coefficients depending on the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSpace H] 
    {ν : Measure G} {η : Measure H} 
    {W : G → Kernel d →ₗ[ℝ] Hilbert μ} {V : Kernel e →ₗ[ℝ] Hilbert μ}
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u u' : Family d μ} {v v' : Family e μ}

def Aligned (hp : Continuous p) (law : smoothLaw e) (η : Measure H) (ν : Measure G)
    (σ : DyadicLaw G) (S : Action G (Hilbert μ)) (u : Family d μ) (v : Family e μ) : Prop :=
  ∀ n : ℕ, Matches hp law η ν
    (fun y => (S.T (σ.act n y)).toLinearMap.comp (u n)) (v n)

namespace Aligned

variable {hp law}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem add (a : Aligned hp law η ν σ S u v) (b : Aligned hp law η ν σ S u' v') :
    Aligned hp law η ν σ S (u+u') (v+v') := by
  intro n
  have h := (a n).add (b n)
  simp only [Pi.add_apply,LinearMap.comp_add]
  exact h

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem smul (a : Aligned hp law η ν σ S u v) (c : ℕ → ℝ) :
    Aligned hp law η ν σ S (fun n => c n • u n) (fun n => c n • v n) := by
  intro n
  have h := (a n).smul (c n)
  simp only [LinearMap.comp_smul]
  exact h

variable [BorelSpace H] [IsHaarMeasure η] [IsMulRightInvariant η]

theorem derivative (a : Aligned hp law η ν σ S u v) (x : M) :
    Aligned hp law η ν σ S (D law' x u) (D law (d.logHom e p hp x) v) :=
  fun n => (a n).derivative law' x

theorem power (a : Aligned hp law η ν σ S u v) (x : M) (b : ℕ) :
    Aligned hp law η ν σ S ((D law' x ^ b) u) ((D law (d.logHom e p hp x) ^ b) v) := by
  induction b with
  | zero => simpa using a
  | succ b ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    exact ih.derivative law' x

variable [BorelSpace G] [IsHaarMeasure ν] [IsMulRightInvariant ν]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]

theorem first (hp : Continuous p) (law : smoothLaw e) {f : ℕ → G → Hilbert μ} {k : ℕ → H → Hilbert μ}
    (hf : ∀ n, Continuous (f n)) (hk : ∀ n, Continuous (k n))
    (h : ∀ (n : ℕ) y z, f n (y*p z) = f n y + S.T (σ.act n y) (k n z)) (x : M) :
    Aligned hp law η ν σ S
      (D law' x (fun n => pair η _ (hk n)))
      (D law (d.logHom e p hp x) (fun n => pair ν _ (hf n))) :=
  fun n => incoming_match hp law law' (fun y => S.T (σ.act n y)) (hk n) (hf n) (h n) ν η x

end Aligned

end QINilpotent.PaperI.Transfer
