module

public import QINilpotent.PaperII.LargeLine.Conclusion

/-! Powers along a fixed lowering direction and the integral highest label. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {m q j i : ℕ}

include d in
theorem single_node : α ∈ nodes M D := by
  refine ⟨d.pos,?_⟩
  rw [d.single]
  intro β a γ c t
  rw [Set.mem_singleton_iff] at a c
  subst β γ
  exact d.ne (add_left_cancel (t.trans (add_zero _).symm))

include d h in
theorem mark_positive : 0 < μ (coroot α) := by
  obtain ⟨β,a,b⟩ := h.component (J := nodes M D) Subset.rfl ⟨_,d.single_node⟩
    (fun _ _ _ z _ => z)
  have f : β ∈ positive M D := a.1
  rw [d.single,Set.mem_singleton_iff] at f
  subst β
  exact (h.active_iff d.pos).mp b

noncomputable def rung (x : V) (u : U) (n : ℕ) := (d.lower u ^ n) x

theorem rung_zero (u : U) : d.rung x u 0 = x := by rw [rung,pow_zero,one_apply_eq_self]

theorem rung_succ (u : U) (n : ℕ) :
    d.rung x u (n+1) = d.lower u (d.rung x u n) := by
  rw [rung,pow_succ',mul_apply_eq_comp,rung]

theorem rung_smul (t : ℝ) (u : U) (n : ℕ) :
    d.rung x (t • u) n = t^n • d.rung x u n := by
  rw [rung,rung,map_smul,smul_pow,smul_apply]

theorem normal_direction (a : ‖u‖ = 1) : UnitLowering M α (d.lower u) :=
  ⟨d.member u,by rw [d.inner,real_inner_self_eq_norm_sq,a,one_pow]⟩

include h

theorem rung_weight (u : U) (n : ℕ) : d.rung x u n ∈ hSpace T (μ - (n:ℝ) • α) := by
  induction n with
  | zero => simpa [rung] using h.top
  | succ n ih =>
    rw [d.rung_succ,Nat.cast_succ,add_smul,one_smul,← sub_sub,sub_eq_add_neg _ α]
    exact root_shift (d.member u) ih

theorem rung_end (e : μ (coroot α) = q) (a : ‖u‖ = 1) :
    d.rung x u q ≠ 0 ∧ d.rung x u (q+1) = 0 := by
  obtain ⟨n,k,t⟩ := (d.normal_direction a).length d.toChamber d.ne
    (mem_hSpace.mp h.top (coroot α)) (d.kills h u) h.nonzero
  have v : n = q := Nat.cast_injective (k.symm.trans e)
  subst n
  exact t

end Data

end QINilpotent.PaperII.RankOne
