module

public import QINilpotent.PaperI.ScaleUniform.Uniform

/-! The stationary first velocity is tested by scalar rows. The mean is a map between the first layers. -/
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

structure FirstVelocity : Prop where
  source : ∀ x, A (P.pr 0 x) = A x
  target : ∀ x, Q.pr 0 (A x) = A x
  realise : ∀ g u, (S.T g u : Ω → ℝ) =ᵐ[μ] u ∘ F.shift g
  all : ∀ u a, All (η u a)
  centred : ∀ u a, η u a ∈ (Space.fixed S ⊤).Wᗮ
  integrated : ∀ u g, F.defect Q e A u g =ᵐ[μ] ((Scalar.integral e S (η u) g : Hilbert μ) : Ω → ℝ)

namespace FirstVelocity

variable {F P Q A S η} (v : F.FirstVelocity P Q A S η)

def spatial : Spatial S where
  shift := F.shift
  mp := F.mp
  apply := v.realise

include v in
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] in
theorem log_sum (g k : G) : A (e.exp.symm (g*k)) = A (e.exp.symm g) + A (e.exp.symm k) := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  obtain ⟨y,rfl⟩ := e.exp.surjective k
  rw [e.exp.symm_apply_apply,e.exp.symm_apply_apply]
  have h := P.first 1 (P.dil 1 x) (P.dil 1 y)
  rw [P.prod_scale one_ne_zero,P.dil_one,P.dil_one,P.dil_one] at h
  change A (e.product (x,y)) = _
  rw [← v.source (e.product _),h,map_add,v.source,v.source]

end FirstVelocity
end Cocycle

end QINilpotent.PaperI.Scaling
