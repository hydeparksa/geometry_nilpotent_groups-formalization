module

public import QINilpotent.PaperII.Wall.Witness

/-! A full-support loss contains every indicated node at least
once. An active outside label forces activity of the chosen root. -/
@[expose] public section
namespace QINilpotent.PaperII.Wall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit FirstRow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {g : Generated G D μ} {o : Outside G D J H}

structure Full (J : Set (T →ₗ[ℝ] ℝ)) (ξ : T →ₗ[ℝ] ℝ) : Prop where
  mem : ξ ∈ AddSubmonoid.closure J
  contains : ∀ α ∈ J, ∃ δ ∈ AddSubmonoid.closure J, ξ = α + δ

omit [FiniteDimensional ℝ V] in
theorem Full.add (h : Full J ξ) (u : η ∈ AddSubmonoid.closure J) : Full J (ξ+η) := by
  refine ⟨add_mem h.mem u,fun α a => ?_⟩
  obtain ⟨δ,f,e⟩ := h.contains α a
  exact ⟨δ+η,add_mem f u,by rw [e,add_assoc]⟩

omit [FiniteDimensional ℝ V] in
theorem Full.single (α : T →ₗ[ℝ] ℝ) : Full {α} α := by
  refine ⟨AddSubmonoid.subset_closure (mem_singleton α),?_⟩
  rintro _ rfl
  exact ⟨0,zero_mem _,(add_zero _).symm⟩

theorem activity (g : Generated G D μ) (j : J ⊆ nodes G D) (o : Outside G D J H)
    (b : β ∈ nodes G D) (n : β ∉ J) (a : β ∈ active G D μ)
    (l : Leading (Loss.quotient g o) D ((Loss.quotient g o).label β) x γ Y)
    (q : γ ∈ positive G D) : γ ∈ active G D μ := by
  obtain ⟨K,k⟩ := outside g.toChamber (show nodes G D \ {β} ⊆ nodes G D from sdiff_subset)
  have f : ∀ α ∈ J, α K = 0 := fun α m => k.vanish _ ⟨j m,fun e => n ((mem_singleton_iff.mp e) ▸ m)⟩
  have v : γ - β ∈ Submodule.span ℝ J := (Submodule.Quotient.mk_eq_zero _).mp
    (show (Loss.quotient g o).label (γ - β) = 0 by rw [map_sub,l.outside,sub_self])
  have e : γ K = 1 := (sub_eq_zero.mp (show γ K - β K = 0 from
    (show Submodule.span ℝ J ≤ LinearMap.ker (LinearMap.applyₗ K :
      (T →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) from Submodule.span_le.mpr fun _ m => f _ m) v)).trans
      (k.unit _ b (fun u => u.2 rfl))
  have p (ξ) (m : ξ ∈ AddSubmonoid.closure (nodes G D)) :
      ξ K * μ (sharp T β) ≤ μ (sharp T ξ) := by
    induction m using AddSubmonoid.closure_induction with
    | mem α r =>
      by_cases z : α = β
      · subst α
        rw [k.unit _ b (fun u => u.2 rfl),one_mul]
      rw [k.vanish _ ⟨r,z⟩,zero_mul]
      exact g.nonneg g.highest r.1
    | zero => simp
    | add α ν _ _ u v =>
      rw [LinearMap.add_apply,add_mul,map_add,map_add]
      exact add_le_add u v
  have h := p _ (simple_loss g.toChamber q)
  rw [e,one_mul] at h
  exact ⟨q,a.2.trans_le h⟩

end QINilpotent.PaperII.Wall
