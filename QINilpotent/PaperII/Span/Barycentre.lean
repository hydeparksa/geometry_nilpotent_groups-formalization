module

public import QINilpotent.PaperII.Span.Transport

/-! Use the sum of the dual vectors of all generating
weights. They take the same value there. A positive root takes
a strictly positive value precisely when it acts at some generator. -/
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

noncomputable def Family.axis (f : Family G D μ S) : T := ∑ ν ∈ f.finite.toFinset, sharp T ν

theorem Family.axis_value (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S) :
    α f.axis = β f.axis := by
  obtain ⟨A,m,rfl⟩ := f.translate a b
  let h := (mem_Mstar.mp m).1
  rw [axis,map_sum,map_sum]
  refine Finset.sum_nbij h.twist ?_ (twist_inj h).injOn ?_ (fun _ _ => (twist_pair h _ _).symm)
  · intro ν w
    exact f.finite.mem_toFinset.mpr (f.shift m (f.finite.mem_toFinset.mp w))
  rw [f.finite.coe_toFinset]
  intro ν w
  refine ⟨h.adjoint.twist ν,f.shift (adj_Mstar m) w,?_⟩
  apply LinearMap.ext
  intro H
  obtain ⟨H,rfl⟩ := h.onT.surjective H
  rw [h.twist_onT,h.adj_twist]

theorem Family.axis_dominant (f : Family G D μ S) : Dominant G D f.axis := by
  intro α a
  rw [axis,map_sum]
  refine Finset.sum_nonneg fun ν w => ?_
  rw [sharp_symm]
  exact f.nonneg (f.highest (f.finite.mem_toFinset.mp w)) a

theorem Family.axis_pos (f : Family G D μ S) (p : α ∈ positive G D) :
    0 < α f.axis ↔ ∃ ν ∈ S, α ∈ active G D ν := by
  have n (ν) (w : ν ∈ f.finite.toFinset) : 0 ≤ α (sharp T ν) := by
    rw [sharp_symm]
    exact f.nonneg (f.highest (f.finite.mem_toFinset.mp w)) p
  rw [axis,map_sum]
  constructor
  · intro a
    by_contra! h
    apply a.ne'
    refine (Finset.sum_eq_zero_iff_of_nonneg n).mpr fun ν w =>
      Eq.symm <| (n ν w).eq_of_not_lt (fun k => h ν (f.finite.mem_toFinset.mp w) ⟨p,?_⟩)
    rwa [sharp_symm]
  rintro ⟨ν,w,k⟩
  exact Finset.sum_pos' n ⟨ν,f.finite.mem_toFinset.mpr w,by rw [sharp_symm]; exact k.2⟩

theorem Family.strict_axis (f : Family G D μ S) (w : ν ∈ S) :
    cyclic G (hSpace T ν) ≤ faceSpace {γ : T →ₗ[ℝ] ℝ | γ = ν ∨ γ f.axis < ν f.axis} :=
  f.strict (f.highest w) f.axis_dominant fun _ a => (f.axis_pos a.1).mpr ⟨ν,w,a⟩

theorem Family.covers (f : Family G D μ S) (h : ∀ ν ∈ S, cyclic G (hSpace T ν) ≤ faceSpace R) :
    hWeights T ⊆ R := by
  intro ν w
  by_contra n
  have t := off_face f.torus.toCommuting n
  rw [f.spans h,Submodule.top_orthogonal_eq_bot] at t
  exact w (bot_unique t)

theorem Family.exposes (f : Family G D μ S) : Exposes f.axis (μ f.axis) S := by
  have b : hWeights T ⊆ {α : T →ₗ[ℝ] ℝ | α ∈ S ∨ α f.axis < μ f.axis} := by
    refine f.covers fun ν w => (f.strict_axis w).trans (face_mono ?_)
    rintro γ (rfl|l)
    · exact Or.inl w
    exact Or.inr (l.trans_eq (f.axis_value w f.first))
  refine ⟨f.occurs,fun ν w => ?_,fun ν w => ⟨fun a => f.axis_value a f.first,fun e => ?_⟩⟩
  · rcases b w with a|l
    · exact (f.axis_value a f.first).le
    exact l.le
  exact (b w).resolve_right (fun k => k.ne e)

end QINilpotent.PaperII.Span
