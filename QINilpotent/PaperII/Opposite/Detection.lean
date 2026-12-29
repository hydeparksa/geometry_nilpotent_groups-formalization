module

public import QINilpotent.PaperII.Opposite.Radical

/-! Detection by simple raisings at internal weight zero, and existence of a non-zero internal weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

def Detected (a : Option ι → ℤ) := ∀ z ∈ s₀.fibre a, s₀.singular z → z = 0

theorem detected_first (f : Frame (fullGroup H.horizontal) Y μ x) (j : a none = 1)
    (n : a ≠ Serre.unit none) : s₀.Detected a := by
  intro z h k
  have t : s₀.level 0 ≤ (ℝ ∙ z)ᗮ := by
    refine s₀.cyclic f ?_ ?_
    · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (s₀.perpendicular (by simp [Serre.unit]) (by simp [Serre.unit,j]) n.symm
          (s₀.enter f.top) h)
    intro o y _
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [← ContinuousLinearMap.adjoint_inner_right,k _,inner_zero_right]
  exact inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (t (s₀.in_level j h)))

theorem detected_second (f : Frame (fullGroup H.horizontal) Y μ x) (j : a none = 2)
    (p : Opposite d.matrix a) : s₀.Detected a := fun _ h k => s₀.second_singular f k j h p

theorem noncentral (p : s₀.Detected a) (j : a none = (n:ℤ)+1)
    (h : s₀.level n ≠ ⊥) : Table.Noncentral s₀.present a := by
  obtain ⟨b,k,t⟩ := s₀.nonzero_level h
  obtain ⟨v,rfl⟩ := offset_exists (k.trans j.symm)
  by_cases e : v = 0
  · rw [e,offset_zero] at t
    obtain ⟨z,g,q⟩ := (Submodule.ne_bot_iff _).mp t.2
    have r : ¬ s₀.singular z := fun y => q (p _ g y)
    unfold singular at r
    push Not at r
    obtain ⟨o,l⟩ := r
    have u : offset a (Serre.unit o) = a - Serre.unit (some o) := by
      funext i; cases i <;> simp [Serre.unit,Pi.single_apply]
    refine ⟨Serre.unit o,?_,fun w => ?_⟩
    · rw [u]
      exact ⟨by simpa [Serre.unit] using t.1,(Submodule.ne_bot_iff _).mpr
        ⟨_,s₀.shift_up t.1 g o,l⟩⟩
    simpa [Serre.unit] using congrFun w o
  exact ⟨v,t,e⟩

end Spectrum

end QINilpotent.PaperII.Higher
