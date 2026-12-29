module

public import QINilpotent.PaperII.Chevalley.Kernel

/-! Joint weights separate the components even after projection. Faithfulness on the torus suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι] [CharZero K] [FiniteDimensional K L]
variable (f : L →ₗ⁅K⁆ M)

omit [FiniteDimensional K L] in
theorem images_independent (p : PositiveDatum A) :
    iSupIndep (fun d => (s.signed d).map f.toLinearMap) := by
  let T (i : ι) := ad K M (f (s.H i))
  have g : ∀ i j, Commute (T i) (T j) := by
    intro i j
    apply LinearMap.ext
    intro z
    change ⁅f (s.H i),⁅f (s.H j),z⁆⁆ = ⁅f (s.H j),⁅f (s.H i),z⁆⁆
    rw [leibniz_lie,← LieHom.map_lie,s.hh,map_zero,zero_lie,zero_add]
  have z := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T (fun i j =>
    End.mapsTo_maxGenEigenspace_of_comm (g j i))
  apply (z.comp (p.injective K)).mono
  intro d
  refine le_iInf (fun i => le_trans ?_ End.eigenspace_le_maxGenEigenspace)
  rintro _ ⟨x,h,rfl⟩
  apply End.mem_eigenspace_iff.mpr
  change ⁅f (s.H i),f x⁆ = (mark A i d : K) • f x
  rw [← f.map_lie,s.signed_weight i h,map_smul]

theorem faithful (p : PositiveDatum A) (c : ∀ z ∈ s.torus, f z = 0 → z = 0)
    (h : x ∈ s.generated) (k : f x = 0) : x = 0 := by
  obtain ⟨v,m,e⟩ := (Submodule.mem_iSup_iff_exists_finsupp s.signed x).mp (s.triangular h)
  change ∑ d ∈ v.support, v d = x at e
  rw [← e,map_sum] at k
  have t := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (s.images_independent f p)
    v.support (fun d => f (v d)) (fun d _ => ⟨v d,m d,rfl⟩) k
  rw [← e]
  exact Finset.sum_eq_zero (fun d a => s.kernel_signed f p c (m d) (t d a))

end Chevalley

end QINilpotent.PaperII.Serre
