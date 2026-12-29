module

public import QINilpotent.PaperII.Span.Family
public import QINilpotent.PaperII.Centre.Central

/-! Compact chamber representatives permute the generating
weights and preserve their pairings. Their sets of active roots
therefore have equal cardinality. -/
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

theorem twist_inj (h : Normalises G T A) : Function.Injective h.twist :=
  (show Function.LeftInverse h.adjoint.twist h.twist from h.cancel_twist).injective

theorem twist_pair (h : Normalises G T A) (α β : T →ₗ[ℝ] ℝ) :
    h.twist α (sharp T (h.twist β)) = α (sharp T β) := by
  rw [Centre.trace_dual h,h.twist_onT]

theorem Family.shift (f : Family G D μ S) (m : A ∈ operators (Mstar G D)) (a : α ∈ S) :
    (mem_Mstar.mp m).1.twist α ∈ S := by
  obtain ⟨h,k⟩ := mem_Mstar.mp m
  refine (f.members _).mpr ⟨(f.highest a).translate h k,?_⟩
  rw [← h.space]
  exact translate_top m (f.index a)

theorem Family.translate (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S) :
    ∃ (A : V →L[ℝ] V) (m : A ∈ operators (Mstar G D)), (mem_Mstar.mp m).1.twist α = β := by
  obtain ⟨A,m,e⟩ := f.transitive a b
  let h := (mem_Mstar.mp m).1
  obtain ⟨x,hx,n⟩ := mem_weights.mp (f.occurs b)
  refine ⟨A,m,weight_unique ?_ hx n⟩
  change x ∈ hSpace T (h.twist α)
  rw [← h.space]
  exact e.ge hx

theorem Family.equal_length (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S) :
    α (sharp T α) = β (sharp T β) := by
  obtain ⟨A,m,rfl⟩ := f.translate a b
  exact (twist_pair _ _ _).symm

theorem Chamber.positive_shift (c : Chamber G D) (m : A ∈ operators (Mstar G D))
    (a : α ∈ positive G D) : (mem_Mstar.mp m).1.twist α ∈ positive G D := by
  obtain ⟨X,k,n⟩ := mem_adjointWeights.mp a.2
  obtain ⟨h,l⟩ := mem_Mstar.mp m
  have b : α ∈ roots G T := by
    have e := c.torus.adj_root c.closed c.polar k
    rw [neg_neg] at e
    refine ⟨mem_adjointWeights.mpr ⟨_,e,?_⟩,fun z => a.1.ne (by rw [z,LinearMap.zero_apply])⟩
    exact fun z => n (ContinuousLinearMap.adjoint.injective (z.trans (map_zero _).symm))
  exact ⟨(h.sign c.torus c.closed l b).mpr a.1,
    mem_adjointWeights.mpr ⟨_,h.root c.closed k,fun z =>
      n (rot_injective h.orthogonal (z.trans (map_zero _).symm))⟩⟩

theorem Family.active_le (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S) :
    (active G D α).ncard ≤ (active G D β).ncard := by
  obtain ⟨A,m,rfl⟩ := f.translate a b
  let h := (mem_Mstar.mp m).1
  refine Set.ncard_le_ncard_of_injOn h.twist ?_ (twist_inj h).injOn
    (f.toChamber.finite.subset fun _ p => p.1)
  exact fun γ p => ⟨f.positive_shift m p.1,by rw [twist_pair]; exact p.2⟩

theorem Family.difference (f : Family G D μ S) (a : α ∈ S) (b : β ∈ S)
    (n : active G D α ≠ active G D β) : ∃ γ ∈ active G D α, γ ∉ active G D β := by
  by_contra! h
  exact n (Set.eq_of_subset_of_ncard_le (fun _ m => h _ m) (f.active_le b a)
    (f.toChamber.finite.subset fun _ p => p.1))

end QINilpotent.PaperII.Span
