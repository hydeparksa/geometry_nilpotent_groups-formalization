module

public import QINilpotent.PaperII.PeriodicImage.Surjective

/-! A scalar functional invariant under the ordinary simple pairs annihilates the first layer. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}

structure Fixed (o : ι) (n : ℤ) (φ : Positive K A →ₗ[K] K) : Prop where
  old : ∀ i : Node o, ∀ u ∈ layer K A o n, φ ⁅gen K A i.val,u⁆ = 0
  opposite : ∀ i : Node o, ∀ u ∈ layer K A o n, φ ((lowering K A i.val).value u) = 0

omit [Fintype ι] in
theorem Fixed.vanish_one [CharZero K] (r : Fixed o 1 φ) (h : Model D s o)
    (m : u ∈ layer K A o 1) : φ u = 0 := by
  refine degree_one_vanish ?_ r.old m
  obtain ⟨i,p⟩ := h.marked
  have e := r.opposite i _ (layer_step i (layer_extra K A o))
  rw [lower_ad _ _ _ _ (coeff_upper i (top_letter K A o)),lower_gen,lie_zero,
    zero_sub,axis_other _ _ _ i.property,map_neg,map_smul,neg_eq_zero,smul_eq_zero] at e
  exact e.resolve_left (by simp [p])

theorem Model.section_map [CharZero K] (h : Model D s o) (f : Evaluation s) (p : 0 < n) :
    ∃ g : L →ₗ[K] Positive K A, ∀ x ∈ D.part n, g x ∈ layer K A o n ∧ f.map (g x) = x := by
  let l := f.map.toLinearMap.restrict (p := layer K A o n) (q := D.part n)
    (fun _ m => h.image f m)
  have onto : Function.Surjective l := by
    intro x
    obtain ⟨u,m,e⟩ := h.lift_part f p x.property
    exact ⟨⟨u,m⟩,Subtype.ext e⟩
  obtain ⟨r,e⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  obtain ⟨a,t⟩ := r.exists_extend
  refine ⟨(layer K A o n).subtype.comp a,fun x k => ⟨(a x).property,?_⟩⟩
  have b : l (a x) = ⟨x,k⟩ := by
    have q : a x = r ⟨x,k⟩ := DFunLike.congr_fun t ⟨x,k⟩
    rw [q]
    exact DFunLike.congr_fun e ⟨x,k⟩
  exact congrArg (fun z : D.part n => z.val) b

end QINilpotent.PaperII.PeriodicModel
