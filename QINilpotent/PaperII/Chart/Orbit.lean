module

public import QINilpotent.PaperII.Chart.Limit

/-! Choose the desired linear slice before applying the
local product theorem. Stability under the exposing flow makes
the same slice work globally. -/
@[expose] public section
namespace QINilpotent.PaperII.Chart
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic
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

structure Slice (G : Subgroup (V ≃ₗ[ℝ] V)) (H : T) (E : Submodule ℝ V)
    (P : Submodule ℝ (V →L[ℝ] V)) : Prop where
  lower : P ≤ lowering G H
  spans : P ⊔ stabiliser G E = alg G
  stable : ∀ X ∈ P, ∀ s, turn H.val X s ∈ P

theorem Slice.global (u : Slice G H (faceSpace S) P) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (f : Exposes H r S)
    (a : F ∈ orbit G (faceSpace S)) (h : Transverse (faceSpace S) F) :
    ∃ X ∈ P, F = push (exp X) (faceSpace S) := by
  obtain ⟨s,X,x,v⟩ := hits t hg p f h a u.spans
  have d : H.val ∈ preserving (faceSpace S) := fun _ h => by
    rw [f.eigen h]; exact Submodule.smul_mem _ _ h
  have z := congrArg (push (flow H.val (-s))) v
  rw [← push_mul,← flow_add,neg_add_cancel,flow_unit,push_one,← push_mul,exp_turn,
    push_mul,push_flow d] at z
  exact ⟨_,u.stable X x (-s),z⟩

theorem Slice.chart (u : Slice G H (faceSpace S) P) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (f : Exposes H r S) :
    {F ∈ orbit G (faceSpace S) | Transverse (faceSpace S) F} =
      (fun X => push (exp X) (faceSpace S)) '' (P : Set _) := by
  ext F
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨X,x,v⟩ := u.global t hg p f a h
    exact ⟨X,x,v.symm⟩
  · rintro ⟨X,x,rfl⟩
    exact ⟨⟨_,hg.exp_principal (raising_le _ _ (u.lower x)),rfl⟩,transverse t f (u.lower x)⟩

theorem common_chart (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (f : Exposes H r S) :
    {F ∈ orbit G (faceSpace S) | Transverse (faceSpace S) F} =
      (fun X => push (exp X) (faceSpace S)) '' (lowering G H : Set _) :=
  Slice.chart ⟨le_rfl,lowering_sum t hg f,fun _ m => turn_lower m⟩ t hg p f

end QINilpotent.PaperII.Chart
