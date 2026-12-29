module

public import QINilpotent.PaperI.Families.Samples

/-! Finitely many samples distinguish the elements of a finite-dimensional family. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable {U V : Submodule ℝ (I → L)}

theorem samples (h : U.FG) :
    ∃ t : Finset I, ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → (∀ i ∈ t, x i = y i) → x = y := by
  classical
  have : Module.Finite ℝ U := Module.Finite.iff_fg.mpr h
  let k (i : I) := LinearMap.ker ((LinearMap.proj i : (I → L) →ₗ[ℝ] L).comp U.subtype)
  let d (s : Finset I) := ⨅ i ∈ s, k i
  obtain ⟨_,⟨t,rfl⟩,m⟩ := exists_minimal_of_wellFoundedLT (fun M => M ∈ range d)
    ⟨d ∅,∅,rfl⟩
  refine ⟨t,fun x hx y hy he => funext fun i => ?_⟩
  have le : d (insert i t) ≤ d t :=
    le_iInf fun j => le_iInf fun a => iInf₂_le j (Finset.mem_insert_of_mem a)
  have m' : d t ≤ d (insert i t) := m ⟨_,rfl⟩ le
  have h₀ : (⟨x-y,U.sub_mem hx hy⟩ : U) ∈ d t := by
    simp only [d,Submodule.mem_iInf]
    exact fun j hj => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he _ hj))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp
    ((show d (insert i t) ≤ k i from iInf₂_le i (Finset.mem_insert_self i t)) (m' h₀)))

theorem recognised (h : U.FG) {x : I → L}
    (loc : ∀ s : Finset I, ∃ y ∈ U, ∀ i ∈ s, y i = x i) : x ∈ U := by
  classical
  obtain ⟨s,hs⟩ := samples h
  obtain ⟨y,hy,he⟩ := loc s
  suffices eq : y = x by rwa [← eq]
  ext i
  obtain ⟨z,hz,hf⟩ := loc (insert i s)
  rw [hs hy hz (fun j hj => (he _ hj).trans (hf _ (Finset.mem_insert_of_mem hj)).symm)]
  exact hf i (Finset.mem_insert_self _ _)

end QINilpotent.PaperI.Families
