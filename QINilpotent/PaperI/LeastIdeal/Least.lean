module

public import QINilpotent.PaperI.LeastIdeal.Intersection

/-! The dimension minimiser is least among all attained ideals. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ)

structure Least (F : Cocycle μ G d) (e : ExpChart G L) (S : Action G (Hilbert μ))
    (N : Submodule ℝ M) : Prop where
  ideal : d.ideal N
  attained : F.Attained e S N
  le : ∀ ⦃J⦄, d.ideal J → F.Attained e S J → N ≤ J

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Least.unique (s : F.Least e S N) (t : F.Least e S J) : N = J :=
  le_antisymm (s.le t.ideal t.attained) (t.le s.ideal s.attained)

include h D C

theorem Marked.least : ∃! N, F.Least e S N := by
  classical
  have hex : ∃ n : ℕ, ∃ N : Submodule ℝ M, d.ideal N ∧ F.Attained e S N ∧ finrank ℝ N = n :=
    ⟨_,⊤,fun _ _ _ => Submodule.mem_top,h.top,rfl⟩
  obtain ⟨N,hN,u,he⟩ := Nat.find_spec hex
  have hh : F.Least e S N := by
    refine ⟨hN,u,?_⟩
    intro J hJ v
    have le : N ⊓ J ≤ N := inf_le_left
    have dim : finrank ℝ ↥(N ⊓ J) = finrank ℝ N := by
      refine le_antisymm (Submodule.finrank_mono le) ?_
      rw [he]
      exact Nat.find_min' hex ⟨N ⊓ J,ideal_inf hN hJ,h.intersection D C hN hJ u v,rfl⟩
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq le dim)
  exact ⟨N,hh,fun _ ht => ht.unique hh⟩

theorem Marked.least_lie :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∃! I : LieIdeal ℝ M, F.Least e S I.toSubmodule := by
  intro _ _
  obtain ⟨N,hN⟩ := (h.least D C).exists
  refine ⟨⟨N,fun {x y} hy => hN.ideal x hy⟩,hN,?_⟩
  intro I hI
  exact LieSubmodule.toSubmodule_injective (hI.unique hN)

end Cocycle

end QINilpotent.PaperI.Scaling
