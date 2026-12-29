module

public import QINilpotent.PaperI.CutTwist.Conclusion
public import QINilpotent.PaperI.MarkRows.MeanZero

/-! Paper I, the cuts in the introduction. Use the actual operators on scalar L² and require exactness only for centred closed forms. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}

structure ScalarCuts (e : ExpChart G L) (S : Action G (Hilbert μ))
    (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) : Prop where
  proj : ∀ j v, P j (P j v) = P j v
  symm : ∀ j v w, ⟪P j v,w⟫ = ⟪v,P j w⟫
  comm : ∀ j g v, P j (S.T g v) = S.T g (P j v)
  kill : ∀ j, P j (ones μ) = 0
  strong : ∀ v, Tendsto (fun j => P j v) atTop (𝓝 (v - (∫ o, v o ∂μ) • ones μ))
  solve : ∀ j, ∀ α : L →ₗ[ℝ] Hilbert μ, Scalar.Closed S e α →
    (∀ a, (∫ o, α a o ∂μ) = 0) →
      ∃ u, P j u = u ∧ ∀ a, S.HasD e a u (P j (α a))

theorem expectation (v : Hilbert μ) : (∫ o, v o ∂μ) = ⟪ones μ,v⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with o h
  rw [Real.inner_apply,ones,h,Function.const_apply,one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem fixed_average (h : Stationary S) (v : Hilbert μ) :
    (Space.fixed S ⊤).P v = (∫ o, v o ∂μ) • ones μ := by
  have t : ones μ ∈ (Space.fixed S ⊤).W := (Space.mem_fixed _ _).mpr (fun g _ => h.fixed g)
  have f : ⟪ones μ,ones μ⟫ = 1 := by
    rw [← expectation]
    have w : ⇑(ones μ) =ᵐ[μ] fun _ => (1:ℝ) := Lp.coeFn_const 2 μ (1:ℝ)
    rw [integral_congr_ae w]
    simp
  obtain ⟨r,k⟩ := h.ergodic _ ((Space.fixed S ⊤).mem v)
  have e := (Space.fixed S ⊤).symm (ones μ) v
  rw [(Space.fixed S ⊤).eq t,k,real_inner_smul_right,f,mul_one] at e
  rw [expectation,e,k]

namespace ScalarCuts

variable (h : ScalarCuts e S P)

noncomputable def space (j : ℕ) : Space S where
  W := (P j - ContinuousLinearMap.id ℝ (Hilbert μ)).toLinearMap.ker
  closed := (P j - ContinuousLinearMap.id ℝ (Hilbert μ)).isClosed_ker
  stable := by
    intro g v m
    change P j v - v = 0 at m
    change P j (S.T g v) - S.T g v = 0
    rw [h.comm,sub_eq_zero.mp m,sub_self]

theorem mem (j : ℕ) (v : Hilbert μ) : v ∈ (h.space j).W ↔ P j v = v := sub_eq_zero

theorem projection (j : ℕ) : (h.space j).P = P j := by
  apply ContinuousLinearMap.ext
  intro v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((h.mem _ _).mpr (h.proj j v))
  intro w m
  rw [inner_sub_left,h.symm,(h.mem _ _).mp m,sub_self]

end ScalarCuts

end QINilpotent.PaperI.Cuts
