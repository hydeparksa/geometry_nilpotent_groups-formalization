module

public import QINilpotent.PaperII.Adapted.Operations

/-! Tensor words of bounded length evaluate in the Lie algebra.
We may keep several copies of a word. The kernel of evaluation
records all the relations, including the redundant copies. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Action V W} {q : W →ₗ[ℝ] L}

open Variation
open scoped TensorProduct

structure Words (e : ExpChart G L) (i : V →ₗ[ℝ] L) (n : ℕ)
    (ρ : Action V W) (q : W →ₗ[ℝ] L) : Prop where
  covers : ∀ j, j ≤ n → stratum e i j ≤ LinearMap.range q
  maps : ∀ (a : V →L[ℝ] V) (A : L →ₗ[ℝ] L), (∀ v, A (i v) = i (a v)) →
    (∀ v y, A (e.ad (i v) y) = e.ad (i (a v)) (A y)) →
    ∀ x, A (q x) = q (ρ.act a x)
  reads : ∀ (a : V →L[ℝ] V) (A : L →ₗ[ℝ] L), (∀ x, A (q x) = q (ρ.act a x)) →
    (∀ v, A (i v) = i (a v)) ∧ ∀ j, j < n →
    ∀ v y, y ∈ stratum e i j → A (e.ad (i v) y) = e.ad (i (a v)) (A y)

noncomputable def bracketMap (e : ExpChart G L) (i : V →ₗ[ℝ] L) (q : W →ₗ[ℝ] L) :
    V ⊗[ℝ] W →ₗ[ℝ] L := TensorProduct.lift (LinearMap.mk₂ ℝ
  (fun v x => e.ad (i v) (q x)) (by simp) (by simp) (by simp) (by simp))

noncomputable def stepMap (e : ExpChart G L) (i : V →ₗ[ℝ] L) (q : W →ₗ[ℝ] L) :
    WithLp 2 (W × (V ⊗[ℝ] W)) →ₗ[ℝ] L :=
  (q.coprod (bracketMap e i q)).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem step_apply (e : ExpChart G L) (i : V →ₗ[ℝ] L) (q : W →ₗ[ℝ] L)
    (x : W) (y : V ⊗[ℝ] W) :
    stepMap e i q (WithLp.toLp 2 (x,y)) = q x + bracketMap e i q y := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem bracket_apply (e : ExpChart G L) (i : V →ₗ[ℝ] L) (q : W →ₗ[ℝ] L)
    (v : V) (x : W) : bracketMap e i q (v ⊗ₜ[ℝ] x) = e.ad (i v) (q x) := rfl

theorem Words.step {n : ℕ} (h : Words e i n ρ q) :
    Words e i (n+1) (ρ.plus ((standard V).tensor ρ)) (stepMap e i q) := by
  constructor
  · intro j hj
    rcases j with _ | j
    · intro x hx
      obtain ⟨w,rfl⟩ := h.covers 0 (Nat.zero_le _) hx
      exact ⟨WithLp.toLp 2 (w,0),by rw [step_apply,map_zero,add_zero]⟩
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro z ⟨v,y,hy,rfl⟩
    obtain ⟨w,rfl⟩ := h.covers j (by omega) hy
    exact ⟨WithLp.toLp 2 (0,v ⊗ₜ[ℝ] w),by rw [step_apply,map_zero,zero_add,bracket_apply]⟩
  · intro a A f b x
    obtain ⟨⟨w,y⟩,rfl⟩ := (WithLp.linearEquiv 2 ℝ (W × (V ⊗[ℝ] W))).symm.surjective x
    change A (stepMap e i q (WithLp.toLp 2 (w,y))) = stepMap e i q
      ((ρ.plus ((standard V).tensor ρ)).act a (WithLp.toLp 2 (w,y)))
    rw [Action.plus_apply,step_apply,step_apply,map_add,h.maps a A f b]
    congr 1
    induction y using TensorProduct.inductionOn with
    | tmul v w => rw [Action.tensor_apply,bracket_apply,bracket_apply,b,h.maps a A f b]; rfl
    | add x y d g => rw [map_add,map_add,map_add,map_add,d,g]
  · intro a A f
    have old (x : W) : A (q x) = q (ρ.act a x) := by
      simpa only [step_apply,Action.plus_apply,map_zero,add_zero] using f (WithLp.toLp 2 (x,0))
    refine ⟨(h.reads a A old).1,fun j hj v y hy => ?_⟩
    obtain ⟨w,rfl⟩ := h.covers j (by omega) hy
    rw [old]
    simpa only [step_apply,Action.plus_apply,map_zero,zero_add,Action.tensor_apply,
      bracket_apply,show (standard V).act a = a from rfl] using f (WithLp.toLp 2 (0,v ⊗ₜ[ℝ] w))

universe u

theorem words_exist {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e : ExpChart G L) (i : V →ₗ[ℝ] L) (n : ℕ) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (ρ : Action V W) (q : W →ₗ[ℝ] L), Words e i n ρ q := by
  induction n with
  | zero =>
    refine ⟨V,inferInstance,inferInstance,inferInstance,standard V,i,?_,?_,?_⟩
    · intro j hj
      rw [show j = 0 by omega,stratum]
    · exact fun _ _ f _ => f
    · exact fun _ _ f => ⟨f,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨W,ng,ip,fd,ρ,q,h⟩ := ih
    exact ⟨WithLp 2 (W × (V ⊗[ℝ] W)),inferInstance,inferInstance,inferInstance,_,_,h.step⟩

end QINilpotent.PaperII.Adapted
