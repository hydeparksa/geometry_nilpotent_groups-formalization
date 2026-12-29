module

public import QINilpotent.PaperII.Minimal.Example

/-! The full group of first blocks and its action in red:minimal.
An element has a unique extension to a graded automorphism. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {x : G} {F U : G → G} {B : G ≃ G} {K J : ℝ≥0}
    {a b : V →ₗ[ℝ] V}

structure GradedAut (D : Dilations G) (A : G ≃* G) : Prop where
  cont : Continuous A
  inv : Continuous A.symm
  graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u)

theorem GradedAut.symm {A : G ≃* G} (h : GradedAut D A) : GradedAut D A.symm :=
  ⟨h.inv,h.cont,inverse_graded h.graded⟩

theorem GradedAut.trans {A U : G ≃* G} (h : GradedAut D A) (k : GradedAut D U) :
    GradedAut D (A.trans U) :=
  ⟨k.cont.comp h.cont,h.inv.comp k.inv,fun r hr u => by
    change U (A (D.δ r u)) = D.δ r (U (A u))
    rw [h.graded _ hr,k.graded _ hr]⟩

def extendsBlock (P : Horizontal e D V) (a : V ≃ₗ[ℝ] V) (A : G ≃* G) : Prop :=
  GradedAut D A ∧ ∀ v, A (P.lift v) = P.lift (a v)

theorem extendsBlock.unique {a : V ≃ₗ[ℝ] V} {A U : G ≃* G} (gen : generates P)
    (h : extendsBlock P a A) (k : extendsBlock P a U) : A = U := by
  let q (x : G) := A x * (U x)⁻¹
  have inv (v : V) (y : G) : q (y * P.lift v) = q y := by
    simp only [q,map_mul,h.2,k.2,mul_inv_rev]
    group
  ext y
  exact mul_inv_eq_one.mp ((gen.constant inv y).trans (by simp [q]))

def fullGroup (P : Horizontal e D V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {a | ∃ A, extendsBlock P a A}
  one_mem' := ⟨MulEquiv.refl G,⟨continuous_id,continuous_id,fun _ _ _ => rfl⟩,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨A,hA,h⟩ ⟨U,hU,k⟩
    refine ⟨U.trans A,hU.trans hA,fun v => ?_⟩
    change A (U (P.lift v)) = P.lift (a (b v))
    rw [k,h]
  inv_mem' := by
    rintro a ⟨A,hA,h⟩
    exact ⟨A.symm,hA.symm,inverse_lift (a := a) h⟩

variable [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem blockAt.mem_fullGroup {a : V ≃ₗ[ℝ] V} (h : blockAt P B x a.toLinearMap)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) : a ∈ fullGroup P := by
  obtain ⟨A,lim,gr,lift⟩ := h
  let U := MulEquiv.ofBijective A (lim.bijective hf hi)
  exact ⟨U,⟨(lim.lip hf).continuous,((limitAt.symm (A := U) lim hi).tangent.lip hi).continuous,
    gr⟩,lift⟩

variable [MeasurableSpace G] {μ : Measure G}

theorem irreducibleBlocks.full [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V] {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    (h : irreducibleBlocks H.horizontal μ B) (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (E : Submodule ℝ V) (inv : ∀ a ∈ fullGroup H.horizontal, E.map a.toLinearMap = E) :
    E = ⊥ ∨ E = ⊤ := by
  apply h E
  refine Filter.Eventually.of_forall fun x b hb => ?_
  let a := LinearEquiv.ofBijective b (H.block_equiv hf hi hb).1
  exact inv a (blockAt.mem_fullGroup (a := a) hb hf hi)

end QINilpotent.PaperII
