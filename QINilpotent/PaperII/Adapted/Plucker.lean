module

public import QINilpotent.PaperII.Adapted.Exterior

/-! Recover the space of relations from a single Plücker line.
The degree zero case is included. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

open exteriorPower

variable {n : ℕ} {U : Submodule ℝ W} {A : W →L[ℝ] W} {v : Fin n → W}

theorem wedge_nonzero (hv : LinearIndependent ℝ v) : ιMulti ℝ n v ≠ 0 := by
  intro h
  have a := (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv)
  rw [← inner_ιMulti_self,h,inner_zero_left] at a
  exact a rfl

omit [FiniteDimensional ℝ W] in
theorem wedge_kills (v : Fin n → W) (j : Fin n) :
    ExteriorAlgebra.ι ℝ (v j) * (ιMulti ℝ n v).val = 0 := by
  rw [ιMulti_apply_coe,ExteriorAlgebra.ιMulti_apply]
  exact ExteriorAlgebra.ι_mul_prod_list v j

theorem wedge_detects (hv : LinearIndependent ℝ v) {x : W}
    (h : ExteriorAlgebra.ι ℝ x * (ιMulti ℝ n v).val = 0) : x ∈ Submodule.span ℝ (range v) := by
  by_contra e
  apply wedge_nonzero (hv.finCons e)
  apply Subtype.ext
  rw [ιMulti_apply_coe,ExteriorAlgebra.ιMulti_succ_apply,Fin.cons_zero]
  have eq : Matrix.vecTail (Fin.cons x v : Fin (n+1) → W) = v :=
    funext fun j => Fin.cons_succ (α := fun _ => W) x v j
  rw [eq]
  exact h

theorem wedge_invariant (b : Basis (Fin n) ℝ U) (h : ∀ x ∈ U, A x ∈ U) :
    ∃ c : ℝ, wedgeMap n A (ιMulti ℝ n (U.subtype ∘ b)) =
      c • ιMulti ℝ n (U.subtype ∘ b) := by
  let T := A.toLinearMap.restrict (p := U) h
  refine ⟨LinearMap.det T,Forms.form_sep (fun l => ?_)⟩
  let f := (l.toLinearMap.compAlternatingMap (ιMulti ℝ n)).compLinearMap U.subtype
  rw [wedge_apply,map_smul]
  change f (T ∘ b) = LinearMap.det T • f b
  conv_lhs => rw [f.eq_smul_basis_det b]
  rw [smul_apply,smul_eq_mul,smul_eq_mul,b.det_comp,b.det_self,mul_one,mul_comm]

theorem plucker (b : Basis (Fin n) ℝ U) (ha : Function.Injective A) :
    (∀ x ∈ U, A x ∈ U) ↔ ∃ c : ℝ, wedgeMap n A (ιMulti ℝ n (U.subtype ∘ b)) =
      c • ιMulti ℝ n (U.subtype ∘ b) := by
  refine ⟨wedge_invariant b,?_⟩
  let w := U.subtype ∘ b
  have li : LinearIndependent ℝ w := b.linearIndependent.map' U.subtype U.ker_subtype
  have sp : Submodule.span ℝ (range w) = U := by
    rw [show range w = U.subtype '' range b from range_comp _ _,
      ← Submodule.map_span,b.span_eq,Submodule.map_top,U.range_subtype]
  rintro ⟨c,h⟩
  rw [wedge_apply] at h
  have nz : c ≠ 0 := by
    intro z
    rw [z,zero_smul] at h
    exact wedge_nonzero (li.map' A.toLinearMap (LinearMap.ker_eq_bot.mpr ha)) h
  intro x hx
  rw [← sp] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    apply wedge_detects li
    have d := wedge_kills (A ∘ w) j
    rw [show ιMulti ℝ n (A ∘ w) = _ from h,Submodule.coe_smul_of_tower,mul_smul_comm] at d
    exact (smul_eq_zero.mp d).resolve_left nz
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ u v => rw [map_add]; exact Submodule.add_mem _ u v
  | smul a x _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u

end QINilpotent.PaperII.Adapted
