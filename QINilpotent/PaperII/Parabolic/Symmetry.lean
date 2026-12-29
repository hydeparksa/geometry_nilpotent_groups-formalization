module

public import QINilpotent.PaperII.Parabolic.Piece

/-! The reflection in an internal root preserves the face.
If the coroot is non-negative on J it exchanges its extreme levels. -/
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

theorem mirror_value (h : α ≠ 0) (ν : T →ₗ[ℝ] ℝ) :
    mirror α ν (coroot α) = -ν (coroot α) := by
  rw [mirror,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,coroot_value h]
  ring

theorem mirror_twice (h : α ≠ 0) (ν : T →ₗ[ℝ] ℝ) : mirror α (mirror α ν) = ν := by
  ext Y
  rw [mirror,mirror_value h,LinearMap.sub_apply,LinearMap.smul_apply,mirror,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem mirror_weight (c : Chamber G D) (a : α ∈ positive G D) (b : ν ∈ hWeights T) :
    mirror α ν ∈ hWeights T := by
  obtain ⟨X,u⟩ := unit_exists a
  obtain ⟨x,m,n⟩ := mem_weights.mp b
  have t := (u.normalises c (ne_of_positive a)).horizontal m
  rw [u.twist c (ne_of_positive a)] at t
  exact mem_weights.mpr ⟨_,t,fun z => n (by
    have e := (mem_K.mp (principal_sub _ (u.weyl_mem c))).2
    have l := DFunLike.congr_fun e x
    change ((weyl X)†) (weyl X x) = x at l
    rwa [z,map_zero,eq_comm] at l)⟩

theorem mirror_size (c : Chamber G D) (a : α ∈ positive G D) (ν : T →ₗ[ℝ] ℝ) :
    finrank ℝ (hSpace T (mirror α ν)) = finrank ℝ (hSpace T ν) := by
  obtain ⟨X,u⟩ := unit_exists a
  have h := ne_of_positive a
  have v (β : T →ₗ[ℝ] ℝ) :
      finrank ℝ (hSpace T (mirror α β)) ≤ finrank ℝ (hSpace T β) := by
    rw [← u.weights c h]
    exact Submodule.finrank_map_le _ _
  exact le_antisymm (v _) (by
    have e := v (mirror α ν)
    rwa [mirror_twice h] at e)

theorem Generated.internal (g : Generated G D μ) (j : J ⊆ nodes G D)
    (a : α ∈ positive G D) (m : α ∈ AddSubmonoid.closure J) (b : ν ∈ weights μ J) :
    mirror α ν ∈ weights μ J := by
  obtain ⟨H,d⟩ := outside g.toChamber j
  have f := g.exposes d
  rw [f.on_face _ (mirror_weight g.toChamber a b.1)]
  rw [mirror,LinearMap.sub_apply,LinearMap.smul_apply,loss_vanish d.vanish m,smul_zero,
    sub_zero,(f.on_face ν b.1).mp b]

theorem Generated.upper (g : Generated G D μ) (j : J ⊆ nodes G D)
    (s : ∀ α ∈ J, 0 ≤ α H) (b : ν ∈ weights μ J) : ν H ≤ μ H := by
  obtain ⟨Y,d⟩ := outside g.toChamber j
  obtain ⟨_,w,_⟩ := g.word b.1
  exact (w.restrict d (((g.exposes d).on_face _ b.1).mp b)).nonneg s

theorem Generated.lower (g : Generated G D μ) (j : J ⊆ nodes G D)
    (a : α ∈ positive G D) (m : α ∈ AddSubmonoid.closure J)
    (s : ∀ β ∈ J, 0 ≤ β (coroot α)) (b : ν ∈ weights μ J) :
    -μ (coroot α) ≤ ν (coroot α) := by
  have t := g.upper j s (g.internal j a m b)
  rwa [mirror_value (ne_of_positive a),neg_le] at t

end QINilpotent.PaperII.Parabolic
