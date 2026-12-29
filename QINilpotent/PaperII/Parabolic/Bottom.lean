module

public import QINilpotent.PaperII.Parabolic.Symmetry

/-! Strict positivity on the active nodes suffices for
a unique highest weight on the face. The opposite weight space is
the image of the whole highest space. -/
@[expose] public section
namespace QINilpotent.PaperII.Parabolic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem Generated.first (g : Generated G D μ) (J : Set (T →ₗ[ℝ] ℝ)) :
    μ ∈ weights μ J := ⟨g.highest.occurs,by rw [sub_self]; exact zero_mem _⟩

theorem Generated.witness (g : Generated G D μ) (j : J ⊆ nodes G D) (b : ν ∈ weights μ J) :
    ∃ x, Word G μ J ν x ∧ x ≠ 0 := by
  obtain ⟨H,d⟩ := outside g.toChamber j
  obtain ⟨x,w,n⟩ := g.word b.1
  exact ⟨x,w.restrict d (((g.exposes d).on_face _ b.1).mp b),n⟩

theorem Generated.unique_top (g : Generated G D μ) (j : J ⊆ nodes G D)
    (s : ∀ α ∈ J, 0 ≤ α H) (p : ∀ α ∈ J, α ∈ active G D μ → 0 < α H)
    (b : ν ∈ weights μ J) (e : ν H = μ H) : ν = μ := by
  obtain ⟨x,w,n⟩ := g.witness j b
  clear b
  induction w with
  | start => rfl
  | @lower ν x α X w a l ih =>
    rw [LinearMap.sub_apply] at e
    have d := w.nonneg s
    have f : ν = μ := ih (by linarith [s _ a]) (fun h => n (by rw [h,map_zero]))
    have m := w.weight
    rw [f] at m
    exact (n (g.kill g.highest (j a).1 (fun t => by linarith [p _ a t]) l m)).elim

theorem Generated.unique_bottom (g : Generated G D μ) (j : J ⊆ nodes G D)
    (a : α ∈ positive G D) (m : α ∈ AddSubmonoid.closure J)
    (s : ∀ β ∈ J, 0 ≤ β (coroot α)) (p : ∀ β ∈ J, β ∈ active G D μ → 0 < β (coroot α))
    (b : ν ∈ weights μ J) (e : ν (coroot α) = -μ (coroot α)) : ν = mirror α μ := by
  have t := g.unique_top j s p (g.internal j a m b) (by
    rw [mirror_value (ne_of_positive a),e,neg_neg])
  rw [← t,mirror_twice (ne_of_positive a)]

theorem Generated.wall (g : Generated G D μ) (a : α ∈ nodes G D)
    (u : UnitLowering G α X) (b : ν ∈ weights μ {α}) :
    -μ (coroot α) ≤ ν (coroot α) ∧ (ν (coroot α) = -μ (coroot α) ↔
      hSpace T ν = (hSpace T μ).map (weyl X).toLinearMap) := by
  have j := singleton_subset_iff.mpr a
  have h := ne_of_positive a.1
  have m : α ∈ AddSubmonoid.closure {α} := AddSubmonoid.subset_closure (mem_singleton α)
  have p : ∀ β ∈ ({α} : Set _), 0 < β (coroot α) := by
    rintro _ rfl
    rw [coroot_value h]
    exact zero_lt_two
  have s := fun β k => (p β k).le
  rw [u.weights g.toChamber h]
  refine ⟨g.lower j a.1 m s b,fun e => congrArg (hSpace T)
    (g.unique_bottom j a.1 m s (fun β k _ => p β k) b e),fun e => ?_⟩
  obtain ⟨y,hv,n⟩ := mem_weights.mp b.1
  have l := weight_unique hv (e.le hv) n
  rw [l,mirror_value h]

end QINilpotent.PaperII.Parabolic
