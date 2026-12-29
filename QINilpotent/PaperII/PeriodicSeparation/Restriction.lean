module

public import QINilpotent.PaperII.TraceCasimir.Separate

/-! The coroot operators on a single positive layer have integral weights. The eigenvectors are the homogeneous words. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def link (K : Type*) [Field K] (A : Datum ι) (o : ι) (n : ℤ) :
    stratum K A o n →ₗ[K] Positive K A :=
  (upper K A o).incl.toLinearMap.comp (stratum K A o n).subtype

omit [Fintype ι] in
theorem link_injective : Function.Injective (link K A o n) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

omit [Fintype ι] in
theorem link_onto (p : 0 < n) (m : u ∈ layer K A o n) :
    ∃ z, link K A o n z = u := ⟨⟨⟨u,layer_le p m⟩,stratum_iff.mpr m⟩,rfl⟩

noncomputable def restricted (K : Type*) [Field K] (A : Datum ι) (o : ι) (n : ℤ) :
    Chevalley K (A.base o) (End K (stratum K A o n)) :=
  (system K A o).restrict (stable_stratum K A o n)

theorem integral (K : Type*) [Field K] (A : Datum ι) (p : 0 < n) (i : Node o) :
    IntegralWeights ((restricted K A o n).H i) := by
  let T := (restricted K A o n).H i
  let S := Submodule.span K {x | ∃ l : ℤ, T x = (l:K) • x}
  have e : layer K A o n ≤ S.map (link K A o n) := by
    refine block_le ?_
    intro d t x m
    obtain ⟨z,rfl⟩ := link_onto p (slice_layer m t)
    refine ⟨z,Submodule.subset_span ⟨mark A i.val d,?_⟩,rfl⟩
    apply link_injective
    rw [map_smul]
    exact marked i.val m
  apply top_unique
  intro z _
  obtain ⟨w,h,k⟩ := e (stratum_iff.mp z.property)
  have f : w = z := link_injective k
  exact f ▸ h

end QINilpotent.PaperII.PeriodicModel
