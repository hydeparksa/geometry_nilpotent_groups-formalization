module

public import QINilpotent.PaperII.Pairs.Edge

/-! Non-zero brackets of horizontal weight vectors span the
second layer. Their weight sums form a non-empty finite set as
soon as there is a non-zero triple. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

theorem brackets (l : CompactCase.Lines H T)
    (test : ∀ ⦃α β : T →ₗ[ℝ] ℝ⦄, ∀ ⦃x⦄, x ∈ hSpace T α → ∀ ⦃y⦄, y ∈ hSpace T β →
      e.ad (i x) (i y) ≠ 0 → e.ad (i x) (i y) ∈ M) (x y : V) :
    e.ad (i x) (i y) ∈ M := by
  induction x using l.centre.commuting.weight_induction with
  | zero => simp
  | add x z h k => rw [map_add,map_add e.ad,add_apply]; exact M.add_mem h k
  | mem α x hx =>
    induction y using l.centre.commuting.weight_induction with
    | zero => simp
    | add y z h k => rw [map_add,map_add]; exact M.add_mem h k
    | mem β y hy =>
      by_cases n : e.ad (i x) (i y) = 0
      · rw [n]; exact M.zero_mem
      exact test hx hy n

theorem finite_sums (l : CompactCase.Lines H T) : (sums e i T).Finite := by
  have t := l.centre.commuting.finite_horizontal
  refine (t.image2 (· + ·) t).subset ?_
  rintro _ ⟨α,β,h,rfl⟩
  exact Set.mem_image2_of_mem h.left h.right

theorem nonempty_sums (l : CompactCase.Lines H T) (nz : ∃ x y z, H.tensor.T x y z ≠ 0) :
    (sums e i T).Nonempty := by
  by_contra h
  obtain ⟨x,y,z,ne⟩ := nz
  have hz : e.ad (i y) (i z) ∈ (⊥ : Submodule ℝ L) := by
    refine brackets l ?_ y z
    intro α β v hv w hw n
    exact (h ⟨_,α,β,⟨v,hv,w,hw,n⟩,rfl⟩).elim
  rw [H.tensor_eval,(Submodule.mem_bot ℝ).mp hz,map_zero] at ne
  exact ne rfl

structure Peak (e : ExpChart G L) (i : V →ₗ[ℝ] L) (σ : T →ₗ[ℝ] ℝ) : Prop where
  mem : σ ∈ sums e i T
  max : ∀ τ ∈ sums e i T, τ (sharp T τ) ≤ σ (sharp T σ)

theorem peak (l : CompactCase.Lines H T) (nz : ∃ x y z, H.tensor.T x y z ≠ 0) :
    ∃ σ : T →ₗ[ℝ] ℝ, Peak e i σ := by
  classical
  have f := finite_sums l
  obtain ⟨σ,m,b⟩ := f.toFinset.exists_max_image (fun ν => ν (sharp T ν))
    (by simpa using nonempty_sums l nz)
  exact ⟨σ,f.mem_toFinset.mp m,fun τ h => b τ (f.mem_toFinset.mpr h)⟩

end QINilpotent.PaperII.Pairs
