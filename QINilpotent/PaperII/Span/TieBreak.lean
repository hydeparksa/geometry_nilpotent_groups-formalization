module

public import QINilpotent.PaperII.Span.Slopes

/-! An arbitrarily small tilt selects a unique maximiser of a
finite family, preserving the original maximum set as a constraint. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set (E →ₗ[ℝ] ℝ)} {H : E}

theorem unique_max (fin : S.Finite) (w : ∃ α ∈ S, 0 < α H) :
    ∃ α ∈ S, 0 < α H ∧ ∃ Y, ∀ β ∈ S, β ≠ α → β Y < α Y := by
  obtain ⟨γ,m,pos⟩ := w
  obtain ⟨μ,a,h⟩ := fin.exists_maximalFor (fun ν => ν H) _ ⟨γ,m⟩
  have large (β) (b : β ∈ S) : β H ≤ μ H := le_of_not_gt fun k => k.not_ge (h b k.le)
  let R := {ν ∈ S | ν H = μ H}
  have d : R.Finite := fin.subset fun _ b => b.1
  obtain ⟨Z,t⟩ := generic_direction d
  obtain ⟨α,p,g⟩ := d.exists_maximalFor (fun ν => ν Z) _ ⟨μ,a,rfl⟩
  have u : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ β ∈ S, β ≠ α → β (H + s • Z) < α (H + s • Z) := by
    refine (eventually_all_finite fin).mpr fun β b => ?_
    by_cases n : β = α
    · exact .of_forall fun _ k => (k n).elim
    simp only [map_add,map_smul,smul_eq_mul,p.2]
    rcases (large β b).eq_or_lt with e|e
    · have l : β ∈ R := ⟨b,e⟩
      have k : β Z < α Z := by
        by_contra! h
        exact n (t (mem_insert_of_mem _ l) (mem_insert_of_mem _ p) (le_antisymm (g l h) h))
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [e]
      exact fun _ => add_lt_add_right (mul_lt_mul_of_pos_left k (show 0 < s from hs)) _
    have c : Continuous (fun s : ℝ => μ H + s * α Z - (β H + s * β Z)) := by fun_prop
    have r := (c.tendsto 0).eventually (lt_mem_nhds (by simpa using sub_pos.mpr e :
      0 < μ H + (0:ℝ) * α Z - (β H + 0 * β Z)))
    filter_upwards [r.filter_mono nhdsWithin_le_nhds] with s hs using fun _ => sub_pos.mp hs
  obtain ⟨s,v⟩ := u.exists
  exact ⟨α,p.1,(pos.trans_le (large γ m)).trans_eq p.2.symm,H + s • Z,v⟩

end QINilpotent.PaperII.Span
