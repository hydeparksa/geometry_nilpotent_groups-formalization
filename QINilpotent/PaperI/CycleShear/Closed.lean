module

public import QINilpotent.PaperI.CycleShear.Pair

/-! The weak shear identity tested on the finite chain. The boundary terms sum to zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
namespace Chain
variable (z : Chains L) (θ : Dual ℝ L) (B α : L →ₗ[ℝ] Fourth μ)
variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)
    (hz : boundary e z = 0)
    (curl : ∀ a b u, S.Smooth e u →
      ⟪embed (B a),S.D e b u⟫ - ⟪embed (B b),S.D e a u⟫ =
        ⟪embed (B (e.ad a b)) - embed (α (θ a • b - θ b • a)),u⟫)

include hS law hz curl

theorem divergence : Divergence (indices z) direction (coeff z B) (Y z θ) α S e := by
  intro u d hd
  rw [test_eq]
  have he (i : L × L) :
      ⟪embed (B i.2),d i.1⟫ - ⟪embed (B i.1),d i.2⟫ =
      ⟪embed (α (θ i.1 • i.2 - θ i.2 • i.1)),u⟫ - ⟪embed (B (e.ad i.1 i.2)),u⟫ := by
    have hh := hd.two hS law _ _ _ _ _ (curl i.1 i.2)
    rw [inner_sub_left] at hh
    linarith
  have ht : ⟪embed (B (boundary e z)),u⟫ = 0 := by rw [hz,map_zero,map_zero,inner_zero_left]
  simp only [boundary,Y,read_apply,map_sum,map_smul,sum_inner,real_inner_smul_left,he,
    mul_sub,Finset.sum_sub_distrib] at ht ⊢
  rw [ht,sub_zero]

theorem cycle {R : FourthAction S} (W : Window R e α (directions (indices z) direction (Y z θ)))
    {P : ℕ → Space S} (hP : Common e P) {p : ℕ → Hilbert μ}
    (hp : ∀ j v, S.HasD e v (p j) ((P j).P (embed (α v)))) :
    Tendsto (fun j => ⟪p j,read (wedge α B) z⟫) atTop (𝓝 0) := by
  simp_rw [← form_eq]
  exact window_cycle hS law (divergence z θ B α hS law hz curl) W hp hP

end Chain

end QINilpotent.PaperI.Mark
