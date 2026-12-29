module

public import QINilpotent.PaperII.LightFrame.Span
public import QINilpotent.PaperII.LightFrame.Coordinates

/-! The two highest-vector frames with coroot values two and four. All assertions follow from the same natural action on the null plane. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)

theorem embed_lie (X Y : Matrix I I ℝ) : ⁅pad X,pad Y⁆ = pad ⁅X,Y⁆ := (embed.map_lie X Y).symm

noncomputable def vector : Frame (s.vector p.dimension) U 2 where
  p := s.block (ray t i 1)
  highest := ⟨_,rfl⟩
  live := s.block_ne p.live
  F := pad.comp p.F
  R := pad.comp p.R
  low u := ⟨_,p.low u,rfl⟩
  high u := ⟨_,p.high u,rfl⟩
  total Z l h b := by
    refine Submodule.map_le_iff_le_comap.mpr (p.total (Z.comap pad) l h ?_)
    intro u v
    change pad ⁅p.R u,p.F v⁆ ∈ Z
    rw [← embed_lie]
    exact b u v
  kill u := by
    change ⁅pad (p.R u),s.block _⁆ = _
    rw [s.pad_block (p.high u),p.R_top,map_zero]
  weight u v := by
    change ⁅⁅pad (p.R u),pad (p.F v)⁆,s.block _⁆ = _
    rw [embed_lie,s.pad_block (s.kk (p.high u) (p.low v)),p.pair_top,map_smul]
  mixed u v w := by
    change ⁅⁅pad (p.R u),pad (p.F v)⁆,pad (p.F w)⁆ = pad _
    rw [embed_lie,embed_lie,p.mixed]

noncomputable def quartic : Frame (s.symmetric p.dimension) U 4 where
  p := s.tensor (ray t i 1) (ray t i 1)
  highest := Witt.square_mem p.signature p.apart
  live := s.tensor_ne p.live
  F := p.F
  R := p.R
  low := p.low
  high := p.high
  total := p.total
  kill u := by
    rw [s.tensor_lie (p.high u),p.R_top]
    ext
    simp
  weight u v := by
    rw [s.tensor_lie (s.kk (p.high u) (p.low v)),p.pair_top,s.smul_tensor,s.tensor_smul]
    module
  mixed := p.mixed

end Plane

end QINilpotent.PaperII.LightFrame
