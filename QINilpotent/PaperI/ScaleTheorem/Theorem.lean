module

public import QINilpotent.PaperI.ScaleTheorem.Vector

/-! Paper I §2, intrinsic scaling. The deterministic limit is a graded Lie homomorphism, and the moment bounds are uniform on each compact box. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable (A : L →ₗ[ℝ] M)
variable (S : Action G (Hilbert μ)) (η : Dual ℝ M → L →ₗ[ℝ] Hilbert μ)

def Uniform (Φ : L → M) := ∀ K : Set L, IsCompact K → ∀ p : ℝ≥0∞, p ≠ ∞ →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ x ∈ K,
    lpNorm (fun ω => Q.dil r⁻¹ (F.b (e.exp (P.dil r x)) ω) - Φ x) p μ < ε

structure GradedLimit (Φ : L →L[ℝ] M) : Prop where
  limit : F.Limit P Q Φ
  bracket : ∀ x y, Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y)
  blocks : ∀ i x, Q.pr i (Φ x) = Φ (P.pr i x)
  first : ∀ x, Q.pr 0 (Φ x) = A x
  uniform : F.Uniform P Q Φ

variable {F P Q A S η} (v : F.FirstVelocity P Q A S η)

theorem Limit.uniform_large {Φ : L → M} (s : F.Limit P Q Φ) : F.Uniform P Q Φ := by
  intro K hK p ht ε he
  have hh := tendsto_inv_atTop_nhdsGT_zero.eventually (s.uniform hK p ht he)
  simpa only [scaled,arg,inv_inv] using hh

include v in
theorem FirstVelocity.conclusion (strong : S.Strong) (hb : F.LocallyBounded) :
    ∃ Φ, F.GradedLimit P Q A Φ := by
  have sub := v.sublinear strong
  obtain ⟨Φ,s⟩ := F.exists_limit P Q A hb sub
  refine ⟨s.linear,s,s.bracket,s.blocks,fun x => ?_,s.uniform_large⟩
  rw [s.linear_apply,s.blocks,s.horizontal A hb sub,v.source]

include v in
theorem FirstVelocity.le_scaling (strong : S.Strong) (hj : F.Joint) :
    (∀ B : Set G, IsCompact B → ∀ p : ℝ≥0∞, p ≠ ∞ →
      Small B (fun g => lpNorm (fun ω => Q.pr 0 (F.b g ω) - A (e.exp.symm g)) p μ)) ∧
    (∀ u a (y : Hilbert μ), (∀ t : ℝ, S.T (e.exp (t • a)) y = y) → ⟪y,η u a⟫ = 0) ∧
    ∃ Φ, F.GradedLimit P Q A Φ :=
  ⟨fun _ hB => v.vector_little strong hB, fun u a _ => v.flow_fixed strong u a,
    v.conclusion strong (F.bounds Q e hj)⟩

end Cocycle

end QINilpotent.PaperI.Scaling
