module

public import QINilpotent.PaperI.ListLetters.Contraction
public import QINilpotent.PaperI.AreaLetter.Velocity

/-! Every weighted list contracts uniformly in exponential coordinates.
The constants precede the homomorphism to the physical group. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} {H : Stratified e D i c}

namespace Letters

omit [IsTopologicalGroup G] in
theorem ratio [Fintype ι] (l : Letters σ e w a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j, ((2 : ℝ) ^ a j)⁻¹ ≤ ρ := by
  classical
  have aux (s : Finset ι) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j ∈ s, ((2 : ℝ) ^ a j)⁻¹ ≤ ρ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,le_rfl,zero_lt_one,by simp⟩
    | insert j s _ ih =>
      obtain ⟨ρ,hp,hr,b⟩ := ih
      have t := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (l.positive j)
      refine ⟨max ρ (((2 : ℝ)^a j)⁻¹),hp.trans (le_max_left _ _),
        max_lt hr (inv_lt_one_of_one_lt₀ t),fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|e
      · exact le_max_right _ _
      · exact (b _ e).trans (le_max_left _ _)
  obtain ⟨ρ,hp,hr,b⟩ := aux Finset.univ
  exact ⟨ρ,hp,hr,fun j => b _ (Finset.mem_univ j)⟩

theorem shrinks [Fintype ι] [FiniteDimensional ℝ L]
    (H : Stratified e D i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a) : ∃ C ρ, Shrinks σ e C ρ := by
  obtain ⟨ρ,hp,hr,b⟩ := l.ratio
  have gen (j : ι) : i (v j) ∈ σ.contracting e ρ := by
    refine ⟨‖i (v j)‖,norm_nonneg _,fun n => ?_⟩
    rw [l.scale,length_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (b j) _) (norm_nonneg _)
  have first (x : V) : i x ∈ σ.contracting e ρ := by
    rw [← v.sum_repr x,_root_.map_sum]
    exact Submodule.sum_mem _ (fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (gen j))
  have top := H.eq_top first (fun t _ hy => σ.ad_mem e H.smooth hp hr (first t) hy)
  obtain ⟨C,h⟩ := σ.uniform e top hp hr
  exact ⟨C,ρ,h⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)}

def letter (l : Letters σ e w a) (hS : S.Strong) (P : Spatial S) (j : ι) :
    Areas.Letter e σ S (w j) (a j) := ⟨P,hS,(l.positive j).le,fun n => l.natural n j⟩

end Letters

theorem weighted_shrinks [Fintype ι] [FiniteDimensional ℝ L]
    (U : Geometry.Substitution H) (v : Basis ι ℝ V) (a : ι → ℝ)
    (ha : ∀ j, 0 < a j) : ∃ C ρ, Shrinks (weighted U v a) e C ρ :=
  (weighted_letters U v a ha).shrinks H v

end QINilpotent.PaperI.Transfer
