module

public import QINilpotent.PaperII.AuditExamples.Engel

/-! For the direct product of two free examples each layer is the product of the corresponding layers. We check the generation identity in both factors. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

noncomputable def twin := free_layers.central.pairChart free_layers.central

noncomputable def twinIncl := (incl Plane).prodMap (incl Plane)

noncomputable def twinLayers (k : ℕ) := (layers Plane k).prod (layers Plane k)

theorem twin_ad (x y : L Plane × L Plane) :
    twin.ad x y = ((e full).ad x.1 y.1,(e full).ad x.2 y.2) :=
  free_layers.central.pair_ad free_layers.central x y

theorem twin_step (j : ℕ) : twinLayers (j+1) = Submodule.span ℝ
    {z | ∃ v y, y ∈ twinLayers j ∧ twin.ad (twinIncl v) y = z} := by
  let R := Submodule.span ℝ
    {z | ∃ v y, y ∈ twinLayers j ∧ twin.ad (twinIncl v) y = z}
  apply le_antisymm
  · have pair_mem (x : L Plane) (m : x ∈ layers Plane (j+1)) :
        (x,0) ∈ R ∧ (0,x) ∈ R := by
      rw [free_layers.step] at m
      induction m using Submodule.span_induction with
      | zero => exact ⟨R.zero_mem,R.zero_mem⟩
      | add x y _ _ a b => exact ⟨by simpa using R.add_mem a.1 b.1,by simpa using R.add_mem a.2 b.2⟩
      | smul a x _ m => exact ⟨by simpa using R.smul_mem a m.1,by simpa using R.smul_mem a m.2⟩
      | mem x hx =>
        obtain ⟨v,y,m,rfl⟩ := hx
        constructor
        · exact Submodule.subset_span ⟨(v,0),(y,0),⟨m,Submodule.zero_mem _⟩,
            by rw [twin_ad]; exact Prod.ext rfl (map_zero _)⟩
        · exact Submodule.subset_span ⟨(0,v),(0,y),⟨Submodule.zero_mem _,m⟩,
            by rw [twin_ad]; exact Prod.ext (map_zero _) rfl⟩
    rintro ⟨x,y⟩ m
    change (x,y) ∈ R
    simpa using R.add_mem (pair_mem x m.1).1 (pair_mem y m.2).2
  apply Submodule.span_le.mpr
  rintro _ ⟨v,y,m,rfl⟩
  rw [twin_ad,twinLayers,free_layers.step]
  exact ⟨Submodule.subset_span ⟨v.1,_,m.1,rfl⟩,Submodule.subset_span ⟨v.2,_,m.2,rfl⟩⟩

end QINilpotent.PaperII.Audit.Examples
