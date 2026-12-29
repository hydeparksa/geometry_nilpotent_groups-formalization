module

public import QINilpotent.PaperI.LengthCost.Letters

/-! A leading logarithmic letter determines the cost up to a strict gain. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ} (l : Length D w)
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L} (m : e.matches D U) {x y : L} {a b h q : ℝ}

include m l C

theorem Length.principal [FiniteDimensional ℝ L] {ι : Type*} (s : Finset ι)
    (hx : x ∈ U) (pw : RayPower e w x 1) (hh : 0 < h) (q : ℝ)
    (Y : ι → L) (T A : ι → ℝ)
    (cheap : ∀ i ∈ s, Y i ∈ U ∧ 0 ≤ A i ∧
      ∃ b : ℝ, RayPower e w (Y i) b ∧ A i * b < h) :
    CloseAt h (fun r => w (e.exp ((q*r^h) • x)))
      (fun r => w (e.exp ((q*r^h) • x + ∑ i ∈ s, (T i * r^(A i)) • Y i))) := by
  let v (i : ι) (r : ℝ) := (T i * r^(A i)) • Y i
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range c,
      ∀ i ∈ s, Families.Lines e (l.shorter h) (fun r => factor δ r ^ j • v i r) := by
    refine (Finset.eventually_all _).mpr fun j _ => (s.eventually_all).mpr fun i hi => ?_
    obtain ⟨hy,hA,b,hb,hb'⟩ := cheap i hi
    exact l.slack m hy hb hA hb' _ j
  obtain ⟨δ,hd,hδ⟩ := ((l.shorten m hx pw hh q).and hs).exists
  refine l.difference (x := fun r => e.exp ((q * r^h) • x))
    (y := fun r => e.exp ((q*r^h) • x + ∑ i ∈ s, v i r))
    (fun _ _ => (m _).mpr (U.smul_mem _ hx)) ?_
  refine Families.balance C (x := fun r => (q*r^h) • x) (y := fun r => ∑ i ∈ s, v i r)
    (factor δ) (fun r => (factor_pos δ r).ne') hd ?_
  intro j hj
  have he := Families.Lines.sum C
    (z := fun i r => factor δ r ^ j • v i r) (hδ j (Finset.mem_range.mpr hj))
  have eq : (∑ i ∈ s, fun r => factor δ r ^ j • v i r) =
      fun r => factor δ r ^ j • ∑ i ∈ s, v i r := by
    ext r
    simp only [Finset.sum_apply,Finset.smul_sum]
  rwa [eq] at he

end QINilpotent.PaperI.Scaling
