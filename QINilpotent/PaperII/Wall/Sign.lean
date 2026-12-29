module

public import QINilpotent.PaperII.Wall.Support

/-! Strict positivity on full-support losses. If all internal
pairings vanished and the root were inactive, it would kill the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Wall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit FirstRow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {g : Generated G D μ} {o : Outside G D J H}

theorem Witness.node (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (j : J ⊆ nodes G D) (a : α ∈ J) : α (sharp T γ) ≤ 0 := by
  obtain ⟨X,m,n⟩ := mem_adjointWeights.mp (j a).1.2
  have v := mult_norm g.toChamber m w.root
  rw [w.commutes α a X m,map_zero,sub_zero,mul_assoc,sharp_symm γ α] at v
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_left (v ▸ frob_nonneg _)
    (mul_pos (frob_pos n) (frob_pos w.ne)))

theorem Witness.loss (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (j : J ⊆ nodes G D) (m : ξ ∈ AddSubmonoid.closure J) : ξ (sharp T γ) ≤ 0 := by
  induction m using AddSubmonoid.closure_induction with
  | mem _ a => exact w.node g j a
  | zero => exact le_rfl
  | add _ _ _ _ a b => rw [LinearMap.add_apply]; exact add_nonpos a b

theorem Witness.negative (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (j : J ⊆ nodes G D) (p : γ ∉ active G D μ) : ∃ α ∈ J, α (sharp T γ) < 0 := by
  by_contra! h
  have f : piece μ J ≤ Y.toLinearMap.ker := by
    refine g.piece_le j ?_
    intro ν v b
    change Y v = 0
    induction b with
    | start v => exact g.kill g.highest w.positive p w.root v
    | @lower ν v α X _ a b ih =>
      have u : γ (sharp T α) = 0 := (sharp_symm _ _).trans ((w.node g j a).antisymm (h _ a))
      have c := brackets_vanish g.toChamber b w.root (w.commutes α a X b) u
      have e : X (Y v) - Y (X v) = 0 := DFunLike.congr_fun c v
      rw [ih,map_zero,zero_sub,neg_eq_zero] at e
      exact e
  exact w.acts (fun _ m => f m)

theorem Witness.strict (w : Witness G D μ J x γ Y) (g : Generated G D μ)
    (j : J ⊆ nodes G D) (h : Full J ξ) : 0 < (μ-ξ) (sharp T γ) := by
  rw [LinearMap.sub_apply,sub_pos]
  by_cases b : γ ∈ active G D μ
  · exact (w.loss g j h.mem).trans_lt b.2
  obtain ⟨α,a,v⟩ := w.negative g j b
  obtain ⟨δ,f,rfl⟩ := h.contains α a
  rw [LinearMap.add_apply]
  exact (add_neg_of_neg_of_nonpos v (w.loss g j f)).trans_le (g.nonneg g.highest w.positive)

end QINilpotent.PaperII.Wall
