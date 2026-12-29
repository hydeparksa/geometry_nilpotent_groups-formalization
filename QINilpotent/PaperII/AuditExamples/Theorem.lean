module

public import QINilpotent.PaperII.AuditExamples.Twin

/-! The product satisfies the hypothesis of global affinity despite all cross-factor commutators vanishing. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff



theorem twin_total : (⨆ k, twinLayers k) = ⊤ := by
  let R := ⨆ k, twinLayers k
  have pair_mem (x : L Plane) : (x,0) ∈ R ∧ (0,x) ∈ R := by
    induction x using free_layers.induction with
    | zero => exact ⟨R.zero_mem,R.zero_mem⟩
    | add x y a b => exact ⟨by simpa using R.add_mem a.1 b.1,by simpa using R.add_mem a.2 b.2⟩
    | mem j x m => exact ⟨Submodule.mem_iSup_of_mem j ⟨m,Submodule.zero_mem _⟩,
        Submodule.mem_iSup_of_mem j ⟨Submodule.zero_mem _,m⟩⟩
  apply top_unique
  rintro ⟨x,y⟩ _
  change (x,y) ∈ R
  simpa using R.add_mem (pair_mem x).1 (pair_mem y).2

theorem twin_direct : iSupIndep twinLayers := by
  intro j
  let R := ⨆ k, ⨆ _ : k ≠ j, layers Plane k
  have b : (⨆ k, ⨆ _ : k ≠ j, twinLayers k) ≤ R.prod R := by
    refine iSup_le fun k => iSup_le fun n => ?_
    have a : layers Plane k ≤ R := le_iSup₂ (f := fun m (_ : m ≠ j) => layers Plane m) k n
    exact Submodule.prod_mono a a
  apply Submodule.disjoint_def.mpr
  intro x m t
  have z := Submodule.disjoint_def.mp (free_layers.direct j)
  exact Prod.ext (z _ m.1 (b t).1) (z _ m.2 (b t).2)

theorem product_layers : Layers twin twinIncl twinLayers 3 := by
  refine ⟨free_layers.central.smooth_pair free_layers.central,?_,?_,twin_step,
    twin_total,twin_direct,?_⟩
  · exact fun _ _ p => Prod.ext (free_layers.injective (congrArg Prod.fst p))
      (free_layers.injective (congrArg Prod.snd p))
  · rw [twinIncl,LinearMap.range_prodMap]
    rfl
  · rw [twinLayers,free_layers.stop,Submodule.prod_bot]

theorem cross_commute (x y : Plane) :
    twin.ad (twinIncl (x,0)) (twinIncl (0,y)) = 0 := by
  rw [twin_ad]
  simp [twinIncl]

theorem product_first (v : Plane × Plane)
    (z : ∀ b ∈ twinLayers 1, twin.ad (twinIncl v) b = 0) : v = 0 := by
  apply Prod.ext
  · apply free_first
    intro b m
    have d := z (b,0) ⟨m,Submodule.zero_mem _⟩
    rw [twin_ad] at d
    exact congrArg Prod.fst d
  apply free_first
  intro b m
  have d := z (0,b) ⟨Submodule.zero_mem _,m⟩
  rw [twin_ad] at d
  exact congrArg Prod.snd d

end QINilpotent.PaperII.Audit.Examples
