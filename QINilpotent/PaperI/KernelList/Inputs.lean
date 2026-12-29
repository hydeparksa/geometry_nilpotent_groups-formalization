module

public import QINilpotent.PaperI.KernelList.Free
public import QINilpotent.PaperI.OrderedHidden.Trial

/-! The only inputs needed from the scalar analysis are a diagonal frame,
regular and measured estimates, and one direction excluding primitives.
This direction need not coincide with a chosen diagonal representative. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry Ordered
open scoped Classical ENNReal
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {D J : Subgroup G}

structure Inputs (T : Triple U ℝ) (e : ExpChart G L) (S : Action G (Hilbert μ))
    (N : Submodule ℝ L) (P : L →ₗ[ℝ] U) (D J : Subgroup G)
    (f : Dual ℝ U → G → Hilbert μ) : Prop where
  diagonal : ∃ n : ℕ, Nonempty (Diagonal T (Fin n))
  rad : radical T = T.first
  rates : Rates T D J (fun l g p => size p (f l g))
  line : ∃ d ∈ T.first, NoPrimitive e S N P T d f

variable {n : ℕ} (A : Diagonal T (Fin n)) {d : U}

theorem marks [FiniteDimensional ℝ U] (B : Submodule ℝ U) (hB : T.first ≤ B)
    (hd : d ∈ T.first) :
    ∃ (α : Type) (_ : Fintype α) (m : α → U) (p : Fin n → α) (y : α),
      Submodule.span ℝ (range m) = B ∧ (∀ j, m (p j) = A.s j) ∧ m y = d := by
  let b := Module.finBasis ℝ B
  let α := Option (Fin n ⊕ Fin (finrank ℝ B))
  let m : α → U
    | none => d
    | some (.inl j) => A.s j
    | some (.inr j) => b j
  refine ⟨α,inferInstance,m,fun j => some (.inl j),none,?_,fun _ => rfl,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_|j|j,rfl⟩
    · exact hB hd
    · exact hB (A.s_mem j)
    exact (b j).property
  have E := Submodule.map_span B.subtype (range b)
  rw [b.span_eq,Submodule.map_subtype_top] at E
  refine E.le.trans (Submodule.span_mono ?_)
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact ⟨some (.inr j),rfl⟩

end Kernels

end QINilpotent.PaperI
