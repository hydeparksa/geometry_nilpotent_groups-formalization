module

public import QINilpotent.PaperI.ConjugationPower.Data

/-! Long enough inner segments separate a prescribed degree in the two expansions. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ}
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L}  {A q : ℝ} {b : ℕ}
variable {k : ℕ} {Y : ℕ → L} {v : ℕ → ℝ → ℝ≥0∞ → ℝ}
variable (H : Comparison e D U w k Y v)
variable (hb : b < k) (hA : 0 < A) (cheap : ∀ i ∈ (Finset.range k).erase b, Cheaper e w Y v b A i)

include H

omit [IsTopologicalGroup G] in
theorem Comparison.choose_length
    (ih : ∀ j, b < j → j < k → Gains e w Y v j) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ B < A+b ∧
      ∀ i ∈ (Finset.range k).erase b, Cheaper e w Y v b A i := by
  have hh : ∀ᶠ A : ℝ in atTop,
      ∀ i ∈ (Finset.range k).erase b, Cheaper e w Y v b A i := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have hik := Finset.mem_range.mp mem
    rcases lt_or_gt_of_ne ne with hlo | hhi
    · have hi : (i : ℝ) < b := by exact_mod_cast hlo
      exact Eventually.of_forall fun _ =>
        ⟨⟨1,H.raw i hik,by linarith⟩,⟨1,H.linear i hik,by linarith⟩⟩
    · obtain ⟨⟨u,_,hu,hp⟩,⟨s,hs,hc⟩⟩ := ih i hhi hik
      filter_upwards [eventual_cheaper (d := i*u) (B := b) hu,
        eventual_cheaper (d := i) (B := b) hs] with A ha hb
      exact ⟨⟨u,hp,by linarith⟩,⟨s,hc,hb⟩⟩
  obtain ⟨A,ha,hb,hc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop (B-b)).and hh)).exists
  exact ⟨A,ha,by linarith,hc⟩

include C hb hA cheap in
theorem Comparison.principal [FiniteDimensional ℝ L] (q : ℝ) :
    CloseAt (A+b) (fun r => w (e.exp ((q^(b:ℝ) * r^(A+b)) • Y b)))
      (fun r => w (e.exp (expansion k Y (q*r) (r^A)))) := by
  have hh : ∀ i ∈ (Finset.range k).erase b, Y i ∈ U ∧ 0 ≤ A+i ∧
      ∃ u, RayPower e w (Y i) u ∧ (A+i)*u < A+b :=
    fun i hi => ⟨H.mem i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)),by positivity,
      (cheap i hi).1⟩
  have ht := H.length.principal C H.matched ((Finset.range k).erase b) (H.mem b hb)
    (H.raw b hb) (by positivity : 0 < A + (b:ℝ)) (q^(b:ℝ)) Y (fun i => q^i)
    (fun i => A+i) hh
  apply Below.mono ht
  intro r hr p _ _
  have hr' : 0 < r := by linarith
  have eq (i : ℕ) : (q*r)^i * r^A = q^i * r^(A+i) := by
    rw [mul_pow,Real.rpow_add hr',Real.rpow_natCast]
    ring
  dsimp only [expansion]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb)]
  simp only [eq,Real.rpow_natCast]
  exact le_rfl

end QINilpotent.PaperI.Scaling
