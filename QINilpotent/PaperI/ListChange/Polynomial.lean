module

public import QINilpotent.PaperI.ListChange.Tested

/-! A nonconstant term is encoded by its last letter and a possibly empty
prefix. The identity is proved scale by scale, so even the list of terms
may depend on the scale. -/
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

abbrev Term (M : Type*) := ℝ × M × List M

noncomputable def wordOp {Z : Type*} (law : smoothLaw e) (j : Z → L)
    (w : List Z) : End ℝ (Family e μ) :=
  (w.map fun a => D law (j a)).prod

noncomputable def term {Z : Type*} (law : smoothLaw e) (j : Z → L)
    (w : Term Z) (u : Family e μ) :=
  w.1 • wordOp law j w.2.2 (D law (j w.2.1) u)

noncomputable def differential {Z : Type*} (law : smoothLaw e) (j : Z → L)
    (poly : ℕ → List (Term Z)) (u : Family e μ) : Family e μ :=
  fun n => ((poly n).map (fun w => term law j w u n)).sum

namespace Aligned

variable {hp law}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem zero : Aligned hp law η ν σ S (0 : Family d μ) (0 : Family e μ) := by
  intro n φ ψ
  simp only [Pi.zero_apply,LinearMap.comp_zero,LinearMap.zero_apply,integral_zero,smul_zero]
  exact ⟨integrable_zero _ _ _,trivial⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem sum {Z : Type*} {u : Z → Family d μ} {v : Z → Family e μ}
    (h : ∀ z, Aligned hp law η ν σ S (u z) (v z)) (w : ℕ → List Z) :
    Aligned hp law η ν σ S (fun n => ((w n).map (fun z => u z n)).sum)
      (fun n => ((w n).map (fun z => v z n)).sum) := by
  intro n
  dsimp only
  induction w n with
  | nil => exact (Aligned.zero (d := d) (hp := hp) (law := law) (η := η) (ν := ν) (σ := σ) (S := S)) n
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.comp_add]
    exact (h a n).add ih

variable [BorelSpace H] [IsHaarMeasure η] [IsMulRightInvariant η]

theorem wordOp (a : Aligned hp law η ν σ S u v) (w : List M) :
    Aligned hp law η ν σ S (Transfer.wordOp law' id w u)
      (Transfer.wordOp law (d.logHom e p hp) w v) := by
  induction w with
  | nil => exact a
  | cons x w ih => exact ih.derivative law' x

variable [BorelSpace G] [IsHaarMeasure ν] [IsMulRightInvariant ν]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]

theorem polynomial (hp : Continuous p) (law : smoothLaw e)
    {f : ℕ → G → Hilbert μ} {k : ℕ → H → Hilbert μ}
    (hf : ∀ n, Continuous (f n)) (hk : ∀ n, Continuous (k n))
    (h : ∀ (n : ℕ) y z, f n (y*p z) = f n y + S.T (σ.act n y) (k n z))
    (poly : ℕ → List (Term M)) :
    Aligned hp law η ν σ S
      (differential law' id poly (fun n => pair η _ (hk n)))
      (differential law (d.logHom e p hp) poly (fun n => pair ν _ (hf n))) := by
  apply Aligned.sum _ poly
  intro w
  exact ((Aligned.first (η := η) (ν := ν) law' hp law hf hk h w.2.1).wordOp law' w.2.2).smul
    (fun _ => w.1)

end Aligned

end QINilpotent.PaperI.Transfer
