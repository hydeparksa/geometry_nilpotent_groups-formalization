module

public import QINilpotent.PaperI.CycleNormal.Detection

/-! The projected primitive and the two scalar weak equations of eq:shear. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {V : Piece N (second N) U} (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable {f : Dual ℝ H} {n : ℕ}
namespace Diagonal
variable (D : Diagonal V f n)
variable (hc : Central N) (reg : ∀ i a v, D.x i (V.act (avg ψ) a v) = 0)

noncomputable def alpha (i : Fin n) : L →ₗ[ℝ] Hilbert μ :=
  (eta V.p ψ).flip (D.x i)

noncomputable def passive (i : Fin n) : L →ₗ[ℝ] Hilbert μ :=
  (eta V.p ψ).flip (D.y i)

include reg hn

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem x_row (i : Fin n) (a : L) : (h.rho hS law hn V).rows.s a (D.x i) = 0 := by
  rw [Coeff.row,neg_eq_zero]
  exact LinearMap.ext (reg i a)

include hc in
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
theorem y_row (i : Fin n) (a : L) :
    (h.rho hS law hn V).rows.s a (D.y i) = -(D.shear (avg ψ) i a • D.x i) := by
  rw [Coeff.row]
  exact congrArg Neg.neg (LinearMap.ext (D.shear_apply (avg ψ) hc reg i a))

theorem primitive (i : Fin n) (j : ℕ) (a : L) :
    S.HasD e a (h.prim hS law hn V hP j (D.x i)) ((P j).P (D.alpha (ψ := ψ) i a)) := by
  have hh := (h.solves hS law hn V hP j (D.x i)).2 a
  rwa [Rows.target_apply,D.x_row hS law h hn reg,map_zero,add_zero] at hh

include hS law h in
omit [FiniteDimensional ℝ L] in
theorem closed (i : Fin n) (a b : L) (u : Hilbert μ) (hu : S.Smooth e u) :
    let α := D.alpha (ψ := ψ) i
    ⟪α a,S.D e b u⟫ - ⟪α b,S.D e a u⟫ = ⟪α (e.ad a b),u⟫ := by
  have hh := h.eta_closed hS law hn V a b (D.x i) u hu
  rw [D.x_row hS law h hn reg,D.x_row hS law h hn reg,map_zero,map_zero,add_zero,sub_zero] at hh
  exact hh

include hc hS law h in
omit [FiniteDimensional ℝ L] in
theorem curl (i : Fin n) (a b : L) (u : Hilbert μ) (hu : S.Smooth e u) :
    let α := D.alpha (ψ := ψ) i
    let B := D.passive (ψ := ψ) i
    let θ := D.shear (avg ψ) i
    ⟪B a,S.D e b u⟫ - ⟪B b,S.D e a u⟫ =
      ⟪B (e.ad a b) - α (θ a • b - θ b • a),u⟫ := by
  intro α B θ
  have hh := h.eta_closed hS law hn V a b (D.y i) u hu
  rw [D.y_row hS law h hn hc reg,D.y_row hS law h hn hc reg,map_neg,map_neg,map_smul,map_smul,
    ← sub_eq_add_neg,sub_neg_eq_add,sub_add] at hh
  rw [map_sub,map_smul,map_smul]
  exact hh

end Diagonal

end QINilpotent.PaperI.Mark
