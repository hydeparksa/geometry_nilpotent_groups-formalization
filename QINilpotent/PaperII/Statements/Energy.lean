module

public import QINilpotent.PaperII.Decay.Criterion

/-! Paper II, intro:energy. Apply the projected criterion with zero exceptional subspace. Control its coordinate norm by the operator norm. -/
@[expose] public section
namespace QINilpotent.PaperII.Statements
open Module NNReal MeasureTheory Measure Filter Topology TopologicalSpace

open Variation

theorem no_rank_one (ι : Type*) [Fintype ι] :
    Projected.noRankOne (⊥ : Submodule ℝ (EuclideanSpace ℝ (ι × ι))) := by
  intro u ξ h k v
  obtain ⟨i,f⟩ := Function.ne_iff.mp h
  obtain ⟨j,g⟩ := Function.ne_iff.mp k
  rw [Projected.complexMember,Submodule.mem_bot,Submodule.mem_bot] at v
  apply mul_ne_zero f g
  apply Complex.ext
  · exact congrArg (fun x : EuclideanSpace ℝ (ι × ι) => x (i,j)) v.1
  exact congrArg (fun x : EuclideanSpace ℝ (ι × ι) => x (i,j)) v.2

universe u v w
variable {G : Type u} {L : Type v} {V : Type w} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

theorem intro_energy (hs : H.tensor.first = ⊥)
    (test : ∀ᶠ m : ℝ in atTop, ∃ P : (L →L[ℝ] L) → ℝ, Cartan.HomologyTest e D P ∧
      P 1 = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a ∈ fullGroup H.horizontal, InBounds m a →
        ∀ A, Realises H a A → 0 < A.det → c * ‖operator a - 1‖^2 ≤ P A) :
    globalAffinity D := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let b := Module.finBasis ℝ V
  let T := Energy.normalPart b ⊥
  apply Decay.red_energy H haar b ⊥ hs (no_rank_one _)
  filter_upwards [test] with m h
  obtain ⟨P,t,z,c,hc,k⟩ := h
  refine ⟨P,t,z,(‖T‖^2+1)/c,by positivity,?_⟩
  intro a v g A r d
  calc
    ‖T (operator a - 1)‖^2 ≤ (‖T‖ * ‖operator a - 1‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
    _ ≤ (‖T‖^2+1) * ‖operator a - 1‖^2 := by rw [mul_pow]; nlinarith [sq_nonneg ‖operator a - 1‖]
    _ = (‖T‖^2+1)/c * (c * ‖operator a - 1‖^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (k a v g A r d) (by positivity)

end QINilpotent.PaperII.Statements
