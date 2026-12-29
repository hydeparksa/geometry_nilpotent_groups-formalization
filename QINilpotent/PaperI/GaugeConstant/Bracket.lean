module

public import QINilpotent.PaperI.GaugeConstant.Stage

/-! Conjugation invariance kills each bracket one term at a time. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {A : Type*} [CommGroup A] (f : H →* A)
namespace Abelian
variable {i : ℕ} (ht : ∀ x ∈ series D (i+1+1), f (d.exp x) = 1)
include ht

theorem bracket (x : M) {y : M} (hy : y ∈ series D i) (t : ℝ) :
    f (d.exp (t • d.ad x y)) = 1 := by
  let C := intrinsic D
  have shift (s : ℝ) : d.Ad (d.exp (s • x)) y - y ∈ series D (i+1) := by
    have hu := derivative_mem_submodule (ExpChart.Ad_deriv D.smooth x y)
      (N := series D (i+1)) (fun r => C.lower x (D.Ad_stable
        (fun _ hw => C.nested (Nat.le_succ i) (C.lower x hw)) hy r)) s
    rwa [zero_smul,d.zero,d.Ad_one] at hu
  let p := (series D (i+1+1)).mkQ
  have he := Cocycle.ad_affine D p x y (fun s =>
    (Submodule.Quotient.mk_eq_zero _).mpr (C.lower x (shift s))) t
  have hm : d.Ad (d.exp (t • x)) y - (y + t • d.ad x y) ∈ series D (i+1+1) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change p _ = 0
    rw [map_sub,map_add,map_smul p,he,sub_self]
  have hw := agree D f ht hm
  rw [d.exp_Ad,map_mul,map_mul,map_inv,mul_comm (f (d.exp _)) (f (d.exp y)),mul_assoc,
    mul_inv_cancel,mul_one,add D f ht y ((series D (i+1)).smul_mem t (C.lower x hy))] at hw
  exact mul_left_cancel (hw.symm.trans (mul_one _).symm)

theorem step (x : M) (hx : x ∈ series D (i+1)) : f (d.exp x) = 1 := by
  suffices ∀ t : ℝ, f (d.exp (t • x)) = 1 by simpa using this 1
  rw [series_succ] at hx
  induction hx using Submodule.span_induction with
  | mem a h => obtain ⟨u,v,hv,rfl⟩ := h; exact bracket D f ht u hv
  | zero => simp [d.zero]
  | add a b _ hb ha h =>
    rw [← series_succ] at hb
    intro t
    rw [smul_add,add D f ht _ ((series D (i+1)).smul_mem _ hb),ha,h,one_mul]
  | smul a b _ h => intro t; rw [smul_smul,h]

end Abelian

end QINilpotent.PaperI.Scaling
