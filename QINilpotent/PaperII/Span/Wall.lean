module

public import QINilpotent.PaperII.Span.Trace

/-! Move from the initial direction against the invariant
axis until the first root wall. The differences between generating
weights are unchanged. If all active sets agree this wall is active
at the original winner. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem Family.first_wall (f : Family G D μ S) :
    ∃ (H : T) (α : T →ₗ[ℝ] ℝ), Dominant G D H ∧ α ∈ positive G D ∧
      0 < α f.axis ∧ α H = 0 ∧ ∀ ν ∈ S, ν ≠ μ → ν H < μ H := by
  let R := {α ∈ positive G D | 0 < α f.axis}
  have fin : R.Finite := f.toChamber.finite.subset fun _ h => h.1
  obtain ⟨β,b⟩ := f.active_nonempty (f.top.highest G) f.irr f.noncompact
  have ne : R.Nonempty := ⟨β,b.1,(f.axis_pos b.1).mpr ⟨μ,f.first,b⟩⟩
  let time (α : T →ₗ[ℝ] ℝ) := α D / α f.axis
  obtain ⟨α,a,l⟩ := fin.exists_minimalFor time _ ne
  refine ⟨D - time α • f.axis,α,?_,a.1,a.2,?_,?_⟩
  · intro γ g
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    rcases (f.axis_dominant _ g).eq_or_lt with z|p
    · rw [← z,mul_zero]
      exact g.1.le
    exact (le_div_iff₀ p).mp (le_of_not_gt fun k => k.not_ge (l ⟨g,p⟩ k.le))
  · rw [map_sub,map_smul,smul_eq_mul,show time α = α D / α f.axis from rfl,div_mul_cancel₀ _ a.2.ne',sub_self]
  intro ν w n
  rw [map_sub,map_sub,map_smul,map_smul,f.axis_value w f.first]
  exact sub_lt_sub_right (f.wins w n) _

theorem Family.wall (f : Family G D μ S)
    (same : ∀ ν ∈ S, active G D ν = active G D μ) :
    ∃ (H : T) (α : T →ₗ[ℝ] ℝ), Dominant G D H ∧ α ∈ active G D μ ∧ α H = 0 ∧
      ∀ ν ∈ S, ν ≠ μ → ν H < μ H := by
  obtain ⟨H,α,k,a,p,z,l⟩ := f.first_wall
  obtain ⟨ν,m,t⟩ := (f.axis_pos a).mp p
  exact ⟨H,α,k,same ν m ▸ t,z,l⟩

theorem two_le (a : x ∈ E) (b : y ∈ E) (p : LinearIndependent ℝ ![x,y]) : 2 ≤ finrank ℝ E := by
  have l : LinearIndependent ℝ ![(⟨x,a⟩ : E),⟨y,b⟩] := by
    apply LinearIndependent.of_comp E.subtype
    rwa [show E.subtype ∘ ![(⟨x,a⟩ : E),⟨y,b⟩] = ![x,y] by funext j; fin_cases j <;> rfl]
  simpa using l.fintype_card_le_finrank

theorem Family.large (f : Family G D μ S) (m : ν ∈ S) :
    2 ≤ finrank ℝ (cyclic G (hSpace T ν)) := by
  obtain ⟨α,a⟩ := f.active_nonempty (f.highest m) f.irr f.noncompact
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp a.1.2
  obtain ⟨x,b,k⟩ := mem_weights.mp (f.occurs m)
  have g := le_cyclic G (hSpace T ν) b
  exact two_le (algebra_preserves f.closed _ h.1 _ g) g (f.independent (f.highest m) a h n b k)

end QINilpotent.PaperII.Span
