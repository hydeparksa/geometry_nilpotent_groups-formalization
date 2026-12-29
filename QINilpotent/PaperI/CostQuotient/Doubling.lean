module

public import QINilpotent.PaperI.CostQuotient.Law

/-! The mixed coefficient has a strict doubling error. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}
variable {J : Subgroup (ℝ → G)}
    {K : (ℝ → G) → ℝ → Hilbert μ} {P : (ℝ → G) → (ℝ → G) → ℝ → Hilbert μ}

include T in
theorem ScaleLaw.doubling [Group.IsNilpotent G] (hL : ScaleLaw S h J K P)
    {k : ℝ → G} (hg : g ∈ J) (hk : k ∈ J)
    (sg : Below h (moments (K g)) ∧ Below h (moments (P g g)))
    (sk : Below h (moments (K k)) ∧ Below h (moments (P k k))) :
    Below h (moments (P (g*g) k - (2 : ℝ) • P g k)) := by
  let : Group.IsNilpotent (ℝ → G) := Group.isNilpotent_pi_of_bounded_class
    (Gs := fun _ : ℝ => G) (Group.nilpotencyClass G) (fun _ => le_rfl)
  let a : J := ⟨g,hg⟩
  let b : J := ⟨k,hk⟩
  have hh : TwoLetters ((T.onPower h).comp J.subtype) hL.lower hL.mixed a b := by
    refine hL.at_power T a b ?_
    rintro s (rfl | rfl)
    · exact sg
    · exact sk
  have he := hh.doubling (s := a) (z := b) (.inl rfl) (.inr rfl)
  unfold ScaleLaw.mixed at he
  rw [atPower_smul,atPower_eq] at he
  exact he

end QINilpotent.PaperI.Scaling
