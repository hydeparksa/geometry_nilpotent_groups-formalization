module

public import QINilpotent.PaperII.Adapted.Plucker
public import QINilpotent.PaperII.Adapted.Powers

/-! An irreducible stabiliser of a subspace in a tensor representation
admits a polar decomposition after a change of horizontal coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {ρ : Action V W} {p : W}

open Variation

def conjugate (G : Subgroup (V ≃ₗ[ℝ] V)) (g : V ≃ₗ[ℝ] V) :=
  G.comap (MulAut.conj g⁻¹).toMonoidHom

omit [FiniteDimensional ℝ V] in
theorem mem_conjugate {g : V ≃ₗ[ℝ] V} :
    a ∈ conjugate G g ↔ g⁻¹ * a * g ∈ G := by
  change g⁻¹ * a * g⁻¹⁻¹ ∈ G ↔ _
  rw [inv_inv]

theorem Scalars.conjugate (h : Scalars G) (g : V ≃ₗ[ℝ] V) : Scalars (Adapted.conjugate G g) := by
  intro t ht
  obtain ⟨a,ha,e⟩ := h t ht
  refine ⟨g*a*g⁻¹,mem_conjugate.mpr ?_,?_⟩
  · simpa [mul_assoc] using ha
  · rw [op_mul,op_mul,e,mul_smul_comm,mul_one,smul_mul_assoc,op_inv]

theorem Action.injective (ρ : Action V W) (a : V ≃ₗ[ℝ] V) :
    Function.Injective (ρ.act (operator a)) := by
  intro x y e
  have d := congrArg (ρ.act (operator a⁻¹)) e
  rwa [← ρ.mul,← ρ.mul,inv_op,ρ.one,ρ.one] at d

theorem LineGroup.conjugate (h : LineGroup G ρ p) (g : V ≃ₗ[ℝ] V) :
    LineGroup (conjugate G g) ρ (ρ.act (operator g) p) := by
  intro a
  rw [mem_conjugate,h]
  apply exists_congr
  intro r
  rw [op_mul,op_mul,ρ.mul,ρ.mul]
  constructor
  · intro e
    have d := congrArg (ρ.act (operator g)) e
    rwa [← ρ.mul,op_inv,ρ.one,map_smul] at d
  · intro e
    rw [e,map_smul,← ρ.mul,inv_op,ρ.one]

theorem LineGroup.adapt (h : LineGroup G ρ p) (hs : Scalars G) (hi : Irreducible G) :
    ∃ g : V ≃ₗ[ℝ] V, PolarGroup (Adapted.conjugate G g) := by
  obtain ⟨g,hg,m⟩ := h.minimum hs hi
  refine ⟨g,(h.conjugate g).polar (hs.conjugate g) ?_⟩
  intro A hA
  rw [← ρ.mul]
  exact m _ (by rw [Unimodular,det_mul,abs_mul,show |A.det| = 1 from hA,one_mul]; exact hg)

theorem stabiliser (ρ : Action V W) (U : Submodule ℝ W) (hs : Scalars G) (hi : Irreducible G)
    (h : ∀ a, a ∈ G ↔ ∀ x ∈ U, ρ.act (operator a) x ∈ U) :
    ∃ g : V ≃ₗ[ℝ] V, PolarGroup (Adapted.conjugate G g) := by
  let n := finrank ℝ U
  let b := Module.finBasis ℝ U
  let w := exteriorPower.ιMulti ℝ n (U.subtype ∘ b)
  have hl : LineGroup G (ρ.exterior n) w := fun a =>
    (h a).trans (plucker b (ρ.injective a))
  exact hl.adapt hs hi

end QINilpotent.PaperII.Adapted
