module

public import QINilpotent.PaperII.Roots.Conclusion

/-! A top horizontal weight and its translates. Each translate is a
full weight space killed by all raising operators. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

structure TopWeight (D : T) (μ : T →ₗ[ℝ] ℝ) : Prop where
  occurs : μ ∈ hWeights T
  top : ∀ ν ∈ hWeights T, ν D ≤ μ D

structure Highest (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) : Prop where
  occurs : μ ∈ hWeights T
  kills : ∀ ⦃X⦄, X ∈ raising G D → ∀ ⦃x⦄, x ∈ hSpace T μ → X x = 0

theorem top_exists [Nontrivial V] (t : Commuting G T) (D : T) : ∃ μ, TopWeight D μ := by
  have n : (hWeights T).Nonempty := by
    by_contra h
    have e : (⨆ μ, hSpace T μ) ≤ ⊥ := iSup_le fun μ => by
      by_contra v
      exact h ⟨μ,fun u => v u.le⟩
    rw [t.horizontal.2] at e
    exact top_ne_bot (le_antisymm e bot_le)
  obtain ⟨μ,h⟩ := Set.Finite.exists_maximalFor (fun ν => ν D) _ t.finite_horizontal n
  exact ⟨μ,h.1,fun ν v => le_of_not_gt fun k => k.not_ge (h.2 v k.le)⟩

omit [FiniteDimensional ℝ V] in
theorem TopWeight.unique (h : TopWeight D μ) (k : TopWeight D ν) (s : Separates D (hWeights T)) :
    μ = ν := s h.occurs k.occurs (le_antisymm (k.top _ h.occurs) (h.top _ k.occurs))

theorem TopWeight.highest (h : TopWeight D μ) (G : Subgroup (V ≃ₗ[ℝ] V)) : Highest G D μ := by
  refine ⟨h.occurs,?_⟩
  intro X a x b
  induction a using raising_induction with
  | zero => rfl
  | add X Y _ _ u v => change X x + Y x = 0; rw [u,v,add_zero]
  | mem α d X a =>
    by_contra n
    have e := h.top _ (mem_weights.mpr ⟨_,root_shift a b,n⟩)
    rw [LinearMap.add_apply] at e
    exact (lt_add_of_pos_right (μ D) d).not_ge e

theorem Highest.translate (h : Highest G D μ) (m : Normalises G T A)
    (k : Keeps (raising G D) A) : Highest G D (m.twist μ) := by
  obtain ⟨x,b,n⟩ := mem_weights.mp h.occurs
  refine ⟨mem_weights.mpr ⟨_,m.horizontal b,?_⟩,?_⟩
  · intro e
    have w := DFunLike.congr_fun (mem_K.mp m.orthogonal).2 x
    change (A†) (A x) = x at w
    rw [e,map_zero] at w
    exact n w.symm
  · intro X u y v
    rw [← m.space] at v
    obtain ⟨y,v,rfl⟩ := v
    change X (A y) = 0
    rw [← rot_cross m.orthogonal,h.kills (k.adjoint m.orthogonal u) v,map_zero]

end QINilpotent.PaperII.Orbit
