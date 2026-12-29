module

public import QINilpotent.PaperII.Absolute.First

/-! Orthogonal projection to any one multidegree preserves the simultaneous kernel of the raisings. -/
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
open Serre
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem project_singular (p : 0 < a none) (k : s₀.singular z) :
    ∃ w ∈ s₀.fibre a, s₀.singular w ∧ z-w ∈ (s₀.fibre a)ᗮ := by
  have t : z ∈ s₀.fibre a ⊔ (s₀.fibre a)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨x,h,y,v,rfl⟩ := Submodule.mem_sup.mp t
  refine ⟨x,h,?_,by rwa [add_sub_cancel_left]⟩
  intro o
  have g : s₀.down o (((s₀.down o)†) x) ∈ s₀.fibre a := by
    have r := s₀.shift_down (by simpa [unit] using p) (s₀.shift_up p h o) o
    rwa [sub_add_cancel] at r
  have b : ⟪s₀.down o (((s₀.down o)†) x),x+y⟫ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,k o,inner_zero_right]
  rw [inner_add_right,(Submodule.mem_orthogonal _ _).mp v _ g,add_zero,
    ← ContinuousLinearMap.adjoint_inner_right] at b
  exact inner_self_eq_zero.mp b

theorem simple_of_lines (p : a none = (n:ℤ)+1) (k : s₀.present a)
    (r : RealDegree d.matrix a) (l : ∀ i, ¬s₀.present (a-unit (some i)))
    (d₀ : ∀ b, b none = a none → s₀.present b → b ≠ a → s₀.Detected b)
    (u : w ∈ s₀.fibre a) (t : w ≠ 0) : SimpleTop s₀.down (s₀.level n) w := by
  have h : s₀.singular w := fun i =>
    s₀.absent (by simpa [unit] using k.1) (l i) (s₀.shift_up k.1 u i)
  refine s₀.simple_of_test (s₀.in_level p u) t h ?_
  intro z v g e
  have q : s₀.level n ≤ (ℝ ∙ z)ᗮ := by
    refine s₀.level_le ?_
    intro b c m y f
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    by_cases j : b = a
    · subst b
      obtain ⟨r₀,a₀⟩ := exists_smul_eq_of_finrank_eq_one (s₀.line_of_real k r)
        (x := (⟨w,u⟩ : s₀.fibre a)) (fun b => t (congrArg Subtype.val b)) ⟨_,f⟩
      rw [← show r₀ • w = y from congrArg Subtype.val a₀,real_inner_smul_left,e,mul_zero]
    obtain ⟨x,m₁,s,b₁⟩ := s₀.project_singular (a := b) (by omega) g
    rw [d₀ b (c.trans p.symm) ⟨by omega,m⟩ j x m₁ s,sub_zero] at b₁
    exact (Submodule.mem_orthogonal _ _).mp b₁ _ f
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (q v))

end Spectrum

end QINilpotent.PaperII.Higher
