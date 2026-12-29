module

public import QINilpotent.PaperII.WallVolume.Transport

/-! The normalised action on a word of loss k sees the kth power of a scalar on the short root space. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U R₀ : V →L[ℝ] V}

structure Proportional (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (X U : V →L[ℝ] V) (r : ℝ) : Prop where
  left : Based M Y μ α X
  right : Based M Y μ α U
  rot : ∀ B ∈ rootSpace M T (-α), Roots.rot X B = r • Roots.rot U B

namespace Proportional
variable (m : Proportional M Y μ α X U r)
include m

theorem lowering (g : Parabolic.Word M μ {α} ν x) :
    ∃ k : ℕ, ν = μ - (k:ℝ) • α ∧ X x = r^k • U x := by
  induction g with
  | start h =>
    exact ⟨0,by simp,by rw [m.left.top _ h,m.right.top _ h,pow_zero,one_smul]⟩
  | @lower ν x β B _ a h ih =>
    obtain ⟨k,rfl,eq⟩ := ih
    obtain rfl : β = α := a
    refine ⟨k+1,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,sub_sub]
    · rw [← rot_apply m.left.normal.orthogonal,m.rot B h,smul_apply,eq,map_smul,
        rot_apply m.right.normal.orthogonal,smul_smul,pow_succ']

theorem letter (d : ActivePair M Y μ α) (a : α ∈ nodes M Y)
    (h : x ∈ hSpace T (μ - (k:ℝ) • α)) : X x = r^k • U x := by
  by_cases n : x = 0
  · rw [n,map_zero,map_zero,smul_zero]
  have hw : μ - (k:ℝ) • α ∈ Parabolic.weights μ {α} := by
    refine ⟨mem_weights.mpr ⟨x,h,n⟩,?_⟩
    rw [sub_sub_cancel]
    exact AddSubmonoid.mem_closure_singleton.mpr ⟨k,(Nat.cast_smul_eq_nsmul ℝ _ _).symm⟩
  have t := d.at_piece (singleton_subset_iff.mpr a) hw h
  refine Submodule.span_induction (p := fun v _ => X v = r^k • U v) ?_ ?_ ?_ ?_ t
  · intro y hy
    obtain ⟨l,e,h⟩ := m.lowering hy
    have eq : k = l := Nat.cast_injective (R := ℝ) (smul_left_injective ℝ d.ne (sub_right_inj.mp e))
    rwa [eq]
  · rw [map_zero,map_zero,smul_zero]
  · intro y z _ _ hy hz
    rw [map_add,map_add,hy,hz,smul_add]
  · intro s y _ hy
    rw [map_smul,map_smul,hy,smul_comm]

end Proportional

theorem Proportional.word (m : Proportional (fullGroup H.horizontal) Y μ α X U r)
    (d : ActivePair (fullGroup H.horizontal) Y μ α) (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (h : WallWord e i μ α n k u) : extend H X u = r^k • extend H U u := by
  induction h with
  | first hx => rw [m.left.first,m.right.first,m.letter d a hx,map_smul]
  | more hx _ ih =>
    rw [m.left.ad,m.right.ad,m.letter d a hx,ih,map_smul i,map_smul e.ad,smul_apply,
      map_smul,smul_smul,pow_add]

theorem Proportional.agree (m : Proportional (fullGroup H.horizontal) Y μ α X U 1)
    (d : ActivePair (fullGroup H.horizontal) Y μ α) (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (h : u ∈ wall e i μ α) : extend H X u = extend H U u := by
  rw [word_span] at h
  refine Submodule.span_induction (p := fun v _ => extend H X v = extend H U v) ?_ ?_ ?_ ?_ h
  · rintro y ⟨n,k,h⟩
    rw [m.word d a h,one_pow,one_smul]
  · rw [map_zero,map_zero]
  · intro y z _ _ hy hz
    rw [map_add,map_add,hy,hz]
  · intro s y _ hy
    rw [map_smul,map_smul,hy]

end QINilpotent.PaperII.WallVolume
