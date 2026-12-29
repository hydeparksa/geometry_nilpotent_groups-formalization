module

public import QINilpotent.PaperI.WordPower.Expressions

/-! A local bound at the identity of the graded chart with one exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) {a b : ℝ}
variable {gate : ℝ → Prop} (raw : ∀ X : L, ∃ a : ℝ, 0 ≤ a ∧ gate a ∧ RayPower e w X a)

namespace Split

include l raw

theorem estimate_word {f : ℝ × L → L} (h : P.Word f) (z : L) :
    ∃ a : ℝ, 0 ≤ a ∧ gate a ∧ WordEstimate P w f z a := by
  induction h with
  | ray x hu =>
    obtain ⟨a,ha,hg,hx⟩ := raw (P.pr 0 x)
    exact ⟨a,ha,hg,P.estimate_ray hu hx z⟩
  | join _ _ ih ik =>
    obtain ⟨a,ha,ga,ea⟩ := ih
    obtain ⟨b,hb,gb,eb⟩ := ik
    obtain ⟨K,hK,hh⟩ := ea.raise (le_max_left a b)
    obtain ⟨J,hJ,hj⟩ := eb.raise (le_max_right a b)
    have gg : gate (max a b) := by rcases max_choice a b with he|he <;> rwa [he]
    refine ⟨_,le_max_of_le_left ha,gg,_,hK.add hJ,?_⟩
    filter_upwards [hh,hj] with u hu hv n p hp ht
    rw [atScale,Cocycle.arg_prod P (dy_pos _).ne',add_mul]
    exact (l.mul (Subgroup.mem_top _) (Subgroup.mem_top _) _ hp ht).trans
      (add_le_add (hu n p hp ht) (hv n p hp ht))

theorem estimate_local :
    ∃ (a : ℝ) (K : ℝ≥0∞ → ℝ), 0 ≤ a ∧ gate a ∧ Allowance K ∧
      ∀ᶠ z : ℕ × L in atTop ×ˢ 𝓝 0, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (P.atScale z.1 z.2) p ≤ K p * radius z.1 ^ a := by
  obtain ⟨f,hf,η,he⟩ := P.local_word
  obtain ⟨a,ha,ga,K,hK,hh⟩ := P.estimate_word l raw hf (η 0)
  have hc := he.self_of_nhds.1
  have t : Tendsto (fun z : ℕ × L => (dy z.1,z.2)) (atTop ×ˢ 𝓝 0) (𝓝 (0 : ℝ × L)) :=
    (dy_small.comp tendsto_fst).prodMk_nhds tendsto_snd
  refine ⟨a,K,ha,ga,hK,?_⟩
  filter_upwards [t.eventually he,(hc.tendsto.comp t).eventually hh] with z hz hu
  have h := hu z.1
  simp only [Function.comp_def] at h
  rwa [hz.2] at h

end Split

end QINilpotent.PaperI.Scaling
