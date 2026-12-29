module

public import QINilpotent.PaperII.SymbolComplexRotation.Imaginary

/-! Preserving the signs of both imaginary and non-imaginary roots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}

namespace Adjusts
variable (a : Adjusts d F)

def Preserves : Prop := ∀ β X, d.K.At β X → X ≠ 0 → β ≠ 0 →
  0 < β d.K.dir * a.twist β d.K.dir

theorem preserves (m : MaxSkew (fullGroup H.horizontal) T d.pole (rot F d.pole)) :
    a.Preserves := by
  intro β X p v n
  obtain ⟨χ,h⟩ := d.restrict_root p v
  have x := mem_algebra d.chamber.closed p.1
  have t := a.root p
  have y := a.nonzero v
  have q := a.restrict_root h
  have r : β d.K.dir ≠ 0 := fun u => n (d.detect _ _ p v u)
  have s : a.twist β d.K.dir ≠ 0 := by
    intro u
    have e := d.detect _ _ t y u
    exact n (by rw [← a.cancel_twist β,e,map_zero])
  by_cases z : χ = 0
  · subst χ
    rw [show a.normalises.twist 0 = 0 from rfl] at q
    have e := d.product m d.pole_mem (a.kept d.pole_mem)
      (mem_algebra d.chamber.closed t.1) q y r (d.imaginary t q)
      (a.imaginary (d.imaginary p h))
    exact lt_of_le_of_ne (by rwa [mul_comm]) (mul_ne_zero r s).symm
  have l : χ ∈ roots (fullGroup H.horizontal) T := ⟨h.occurs x v,z⟩
  have e := a.normalises.sign d.chamber.torus d.chamber.closed (mem_Mstar.mp a.member).2 l
  have k := d.chamber.regular _ (a.normalises.permutes d.chamber.closed l)
  have i := d.prior _ _ p v
  have j := d.prior _ _ t y
  rw [d.split_value p v h] at i
  rw [d.split_value t y q] at j
  rcases lt_or_gt_of_ne (d.chamber.regular _ l) with neg|pos
  · exact mul_pos_of_neg_of_neg (i.2 neg) (j.2 (lt_of_le_of_ne
      (not_lt.mp (fun u => neg.not_gt (e.mp u))) k))
  exact mul_pos (i.1 pos) (j.1 (e.mpr pos))

variable {a : Adjusts d F}

theorem Preserves.adj (m : a.Preserves) : a.adj.Preserves := by
  intro β X p v n
  have e := m _ _ (a.adj.root p) (a.adj.nonzero v) (fun u =>
    n (by rw [← a.twist_cancel β,u,map_zero]))
  rwa [a.twist_cancel,mul_comm] at e

theorem Preserves.negative (m : a.Preserves) (p : d.K.At β X') (v : X' ≠ 0)
    (n : β d.K.dir < 0) : a.twist β d.K.dir < 0 :=
  neg_of_mul_pos_right (m _ _ p v (fun z => n.ne (by rw [z]; rfl))) n.le

theorem Preserves.positive (m : a.Preserves) (p : d.K.At β X') (v : X' ≠ 0)
    (n : 0 < β d.K.dir) : 0 < a.twist β d.K.dir :=
  pos_of_mul_pos_right (m _ _ p v (fun z => n.ne' (by rw [z]; rfl))) n.le

end Adjusts

theorem Aligned.oriented (d : Aligned H Y U) (x : A' ∈ operators (fullGroup H.horizontal)) :
    ∃ B ∈ MatrixGroup.principal (fullGroup H.horizontal),
      ∃ F, ∃ a : Adjusts d F, A' = B * F ∧ a.Preserves := by
  obtain ⟨B,h,F,v,e,m⟩ := d.factors x
  exact ⟨B,h,F,v,e,v.preserves m⟩

end SymbolComplex

end QINilpotent.PaperII
