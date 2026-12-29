module

public import QINilpotent.PaperII.SerreIdeal.Generation

/-! The homogeneous subspaces of the ideal span it. Each is finite-dimensional, including in the case of zero extra cost. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}

noncomputable def stratum (K : Type*) [Field K] (A : Datum ι) (o : ι) (n : ℤ) :
    Submodule K (upper K A o) := (layer K A o n).comap (upper K A o).incl.toLinearMap

theorem stratum_iff {x : upper K A o} : x ∈ stratum K A o a ↔ x.val ∈ layer K A o a := Iff.rfl

theorem strata_total (K : Type*) [Field K] (A : Datum ι) (o : ι) :
    (⨆ n, stratum K A o n) = ⊤ := by
  let S := ⨆ n, stratum K A o n
  have t : above K A o ≤ S.map (upper K A o).incl.toLinearMap := by
    refine block_le ?_
    intro d p x h
    have m : x ∈ layer K A o (d o) := layer_mem h
    let y : upper K A o := ⟨x,layer_le p m⟩
    exact ⟨y,Submodule.mem_iSup_of_mem (d o) (stratum_iff.mpr m),rfl⟩
  apply top_unique
  intro u _
  obtain ⟨y,k,e⟩ := t u.property
  have f : y = u := Subtype.ext e
  exact f ▸ k

theorem Realisation.finite_stratum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (R : Realisation V A o) (K : Type*) [Field K] [CharZero K]
    (h : R.Independent) (n : ℤ) : FiniteDimensional K (stratum K A o n) := by
  have := R.finite_layer K h n
  let f : stratum K A o n →ₗ[K] layer K A o n :=
    (upper K A o).incl.toLinearMap.restrict (fun _ m => stratum_iff.mp m)
  exact FiniteDimensional.of_injective f (fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun z : layer K A o n => z.val) e)))

end QINilpotent.PaperII.Serre
