module

public import QINilpotent.PaperI.ChoiceBands.Energy

/-! A scalar observation on any fixed cut is the sum of its restrictions to the spectral bands. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
namespace Exhaustion
variable (A : Exhaustion e S) {i j : ℕ}
variable {f : Space S → ℝ}

theorem projected_limit (hM : Admissible e M) (x : E) :
    Tendsto (fun n => ((A.Q n).meet M).P x) atTop (𝓝 (M.P x)) := by
  have he := A.common.strong (M.P x)
  rw [(Space.fixed S ⊤).kill (hM.free (M.mem x)),sub_zero] at he
  simp_rw [fun n => projected_meet (A.universal n) M,← commute (A.universal _ M)]
  exact he

theorem form_series (hM : Admissible e M) (hf : f ∈ forms S) :
    HasSum (fun i => f ((A.band i).meet M)) (f M) := by
  rw [(A.form_summable M hf).hasSum_iff_tendsto_nat]
  have eq (n : ℕ) : ∑ i ∈ Finset.range n, f ((A.band i).meet M) = f ((A.Q n).meet M) :=
    form_sum hf (R := fun i => (A.band i).meet M) (A.proj_sum M n)
  simp_rw [eq]
  exact form_limit hf (A.projected_limit hM)

theorem series (hM : Admissible e M) (hf : f ∈ observations e S) :
    HasSum (fun i => f ((A.band i).meet M)) (f M) := by
  obtain ⟨g,hg,he⟩ := local_form hf hM
  simp_rw [fun i => he ((A.band i).meet M) inf_le_right,he M le_rfl]
  exact A.form_series hM hg

theorem strong_band {P : ℕ → Space S} (hP : Common e P) (i : ℕ) (x : E) :
    Tendsto (fun n => ((A.band i).meet (P n)).P x) atTop (𝓝 ((A.band i).P x)) := by
  simp_rw [fun n => projected_meet (A.central i) (P n)]
  simpa only [(Space.fixed S ⊤).kill ((A.admissible i).free ((A.band i).mem x)),sub_zero]
    using hP.strong ((A.band i).P x)

theorem band_limit {P : ℕ → Space S} (hP : Common e P) (hf : f ∈ observations e S) (i : ℕ) :
    Tendsto (fun n => f ((A.band i).meet (P n))) atTop (𝓝 (f (A.band i))) :=
  observation_limit hf (A.admissible i) (fun _ => inf_le_left) le_rfl (A.strong_band hP i)

end Exhaustion

end QINilpotent.PaperI.Choices
