module

public import QINilpotent.PaperII.WallLine.Direction

/-! Every proper exposed subface of a wall lies on one of
its two extreme lines. A functional constant along the wall either
exposes the entire wall or misses it. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Data G D μ α}

namespace Data
variable (d : Data G D μ α)
include d

theorem smallest : Face.Smallest (weights μ {α}) := by
  refine ⟨Wall.dimension d.toGenerated d.marked (mem_singleton α),?_⟩
  intro R sub H r f
  have eq (ν) (v : ν ∈ R) := (f.on_face _ (f.subset v)).mp v
  rcases lt_trichotomy 0 (α H) with p|p|p
  · have l : faceSpace R ≤ hSpace T μ := by
      apply face_le
      intro ν v
      have e := (d.order (sub.1 v) p).1 (by rw [eq ν v]; exact f.bound _ d.highest.occurs)
      rw [e]
    exact (Submodule.finrank_mono l).trans d.line.le
  · have l : faceSpace R ≤ hSpace T μ := by
      apply face_le
      intro ν v
      exfalso
      have e (β) (m : β ∈ weights μ {α}) : β H = μ H := by
        obtain ⟨k,_,h⟩ := d.index m
        rw [h,LinearMap.sub_apply,LinearMap.smul_apply,← p,smul_zero,sub_zero]
      refine sub.2 fun β b => (f.on_face _ b.1).mpr ?_
      rw [e β b,← e ν (sub.1 v),eq ν v]
    exact (Submodule.finrank_mono l).trans d.line.le
  have l : faceSpace R ≤ hSpace T (mirror α μ) := by
    apply face_le
    intro ν v
    have q : 0 < α (-H) := by rw [map_neg]; exact neg_pos.mpr p
    have e := (d.order (sub.1 v) q).2.1 (by
      rw [map_neg,map_neg,neg_le_neg_iff,eq ν v]
      exact f.bound _ d.bottom.1)
    rw [e]
  exact (Submodule.finrank_mono l).trans d.bottom_line.le

theorem missing (h : piece μ {α} ≠ ⊤) : ∃ ν ∈ hWeights T, ν ∉ weights μ {α} := by
  by_contra! p
  apply h
  apply top_unique
  rw [← d.whole]
  exact face_mono (fun ν m => p ν m.1)

theorem multiplicity (h : μ (coroot α) = 1) : Edge.multiplicity G α = 1 := by
  obtain ⟨x,m,n⟩ := mem_weights.mp d.highest.occurs
  let f : rootSpace G T (-α) →ₗ[ℝ] hSpace T (mirror α μ) :=
    { toFun := fun Z => ⟨Z.val x,by
        rw [mirror,h,one_smul,sub_eq_add_neg]
        exact root_shift Z.property m⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Z z
    apply Subtype.ext
    by_contra k
    exact d.move d.highest d.marked Z.property k m n (congrArg Subtype.val z)
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective inj).trans d.bottom_line.le)
    (Submodule.one_le_finrank_iff.mpr d.node.1.2)

end Data

end QINilpotent.PaperII.WallLine
