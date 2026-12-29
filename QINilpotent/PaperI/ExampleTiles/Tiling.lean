module

public import QINilpotent.PaperI.ExampleTiles.TileFrame

/-! Assembling arbitrary strips of width at least one. Near a seam both possible local formulae are the identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric

structure Tiling (D : Recipe) where
  tile : H → Tile D
  here : ∀ g, (tile g).height g ∈ Ico (0:ℝ) 1
  same : ∀ g h, (tile g).height h ∈ Ico (0:ℝ) 1 → tile h = tile g

namespace Tiling
variable {D : Recipe} (P : Tiling D)

noncomputable def map : H ≃ H where
  toFun g := (P.tile g).map g
  invFun g := (P.tile g).map.symm g
  left_inv g := by
    dsimp only
    rw [P.same g _ (((P.tile g).stays_half g).mpr (P.here _)),Equiv.symm_apply_apply]
  right_inv g := by
    have h := ((P.tile g).stays_half ((P.tile g).map.symm g)).mp
      (by rw [Equiv.apply_symm_apply]; exact P.here g)
    dsimp only
    rw [P.same g _ h,Equiv.apply_symm_apply]

noncomputable def frame (g : H) := (P.tile g).frame g
noncomputable def increment (g : H) := (P.tile g).increment g

theorem map_eq (g : H) : P.map g = g * P.increment g := (P.tile g).map_eq g

theorem margin {g h : H} (_hy : |g.y-h.y| < 1/8) (ht : P.tile h ≠ P.tile g) :
    (P.tile g).height h ∉ middle := by
  intro u
  exact ht (P.same g h ⟨(Recipe.interior u).1.le,(Recipe.interior u).2⟩)

theorem edge {g h : H} (hy : |g.y-h.y| < 1/8) (ht : P.tile h ≠ P.tile g) :
    (P.tile h).height h ∉ middle := by
  intro u
  have he := abs_lt.mp (((P.tile h).lip g h).trans_lt hy)
  exact ht (P.same h g ⟨by linarith [u.1],by linarith [u.2]⟩).symm

theorem local_maps {g h : H} (hy : |g.y-h.y| < 1/8) :
    P.map h = (P.tile g).map h ∧ P.map.symm h = (P.tile g).map.symm h ∧
    P.frame h = (P.tile g).frame h := by
  change (P.tile h).map h = _ ∧ (P.tile h).map.symm h = _ ∧ (P.tile h).frame h = _
  by_cases ht : P.tile h = P.tile g
  · rw [ht]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨a,b,c⟩ := (P.tile h).support (P.edge hy ht)
  obtain ⟨d,e,f⟩ := (P.tile g).support (P.margin hy ht)
  exact ⟨a.trans d.symm,b.trans e.symm,by simp [Tile.frame,c,f]⟩

theorem near (g : H) : ∀ᶠ h in 𝓝 g,
    P.map h = (P.tile g).map h ∧ P.map.symm h = (P.tile g).map.symm h ∧
    P.frame h = (P.tile g).frame h := by
  have hc : Continuous (fun h : H => |g.y-h.y|) := by fun_prop
  exact (hc.continuousAt.eventually (gt_mem_nhds
    (by norm_num : |g.y-g.y| < (1:ℝ)/8))).mono fun _ h => P.local_maps h

end Tiling

end QINilpotent.PaperI.Examples.Contact
