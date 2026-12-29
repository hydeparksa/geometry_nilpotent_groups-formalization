module

public import QINilpotent.PaperII.Loss.System

/-! The two systems of labels used in the paper. Quotient
labels identify precisely the losses having the same outside part. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

omit [FiniteDimensional ℝ V] in
theorem full_level (μ ξ : T →ₗ[ℝ] ℝ) :
    level μ LinearMap.id ξ = {ν ∈ hWeights T | ν = μ-ξ} := by
  ext ν
  simp only [level,mem_ofPred_eq,LinearMap.id_apply]
  exact and_congr_right fun _ => ⟨fun h => by rw [← h,sub_sub_cancel],
    fun h => by rw [h,sub_sub_cancel]⟩

noncomputable def full (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T)) :
    System G T (T →ₗ[ℝ] ℝ) where
  torus := c.torus
  closed := c.closed
  polar := c.polar
  highest := μ
  direction := D
  label := LinearMap.id
  height := LinearMap.applyₗ D
  eval := fun _ => rfl
  exposed := by
    have e : level μ LinearMap.id 0 = {μ} := by
      rw [full_level,sub_zero]
      exact Subset.antisymm (fun _ m => m.2) (singleton_subset_iff.mpr ⟨u.occurs,rfl⟩)
    rw [e]
    exact expose_singleton u k

theorem full_row (c : Chamber G D) (u : TopWeight D μ) (k : Separates D (hWeights T))
    (ξ : T →ₗ[ℝ] ℝ) : (full c u k).row ξ = hSpace T (μ-ξ) := by
  refine le_antisymm ?_ ((full c u k).enter (by change μ - (μ-ξ) = ξ; rw [sub_sub_cancel]))
  change faceSpace (level μ LinearMap.id ξ) ≤ _
  rw [full_level]
  exact face_le fun _ h => by rw [h.2]

theorem vanish_on_span (d : Outside G D J H) :
    Submodule.span ℝ J ≤ LinearMap.ker (LinearMap.applyₗ H : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) :=
  Submodule.span_le.mpr fun _ m => d.vanish _ m

theorem face_level (g : Generated G D μ) (d : Outside G D J H) :
    level μ (Submodule.span ℝ J).mkQ 0 = Parabolic.weights μ J := by
  ext ν
  simp only [level,Parabolic.weights,mem_ofPred_eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine and_congr_right fun b => ⟨fun m => (d.exact (g.loss b)).2 (vanish_on_span d m),?_⟩
  exact fun m => (show AddSubmonoid.closure J ≤ (Submodule.span ℝ J).toAddSubmonoid from
    AddSubmonoid.closure_le.mpr Submodule.subset_span) m

noncomputable def quotient (g : Generated G D μ) (d : Outside G D J H) :
    System G T ((T →ₗ[ℝ] ℝ) ⧸ Submodule.span ℝ J) where
  torus := g.torus
  closed := g.closed
  polar := g.polar
  highest := μ
  direction := H
  label := (Submodule.span ℝ J).mkQ
  height := (Submodule.span ℝ J).liftQ (LinearMap.applyₗ H) (vanish_on_span d)
  eval := fun _ => rfl
  exposed := by rw [face_level g d]; exact g.exposes d

theorem quotient_row (g : Generated G D μ) (d : Outside G D J H) :
    (quotient g d).row 0 = piece μ J := congrArg faceSpace (face_level g d)

end QINilpotent.PaperII.Loss
