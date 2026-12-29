module

public import QINilpotent.PaperI.ExampleBlock.Tiling

/-! The exact frame, contact condition, and uniform higher derivative estimates for each rotated block. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


namespace Block
variable (B : Block)


noncomputable def matrix (t : ℝ) (s : Lattice.Space) : FrameMap :=
  (mat (rev B.d)).comp ((D.response t B.r⁻¹ (angle s)).comp (mat B.d))

noncomputable def response (s : Lattice.Space) (g : H) : FrameMap :=
  B.matrix B.t (B.act s g)

noncomputable def frame (s : Lattice.Space) (g : H) : FrameMap :=
  ContinuousLinearMap.id ℝ V + B.t • B.response s g

theorem matrix_apply (t : ℝ) (s : Lattice.Space) (v : V) :
    B.matrix t s v = mat (rev B.d) (D.response t B.r⁻¹ (angle s) (mat B.d v)) := rfl

theorem contact (s : Lattice.Space) (g : H) {v : V} (hv : v.2 = 0) :
    (B.frame s g v).2 = 0 := by
  simp [frame,response,B.matrix_apply,mat_apply,Recipe.response_apply,hv]

theorem response_eq (s : Lattice.Space) :
    B.response s = conjugate B.d (B.origin s) B.tiling.response := by
  funext g
  rw [response,matrix,B.origin_mul,(evaluation ((D.response_packet _).slice B.valid)).2,
    ← B.phase_eq]
  rfl

theorem field (s : Lattice.Space) : Field (B.response s) := by
  rw [B.response_eq]
  exact Turn.field _ _ B.tiling.field_response

theorem framed (s : Lattice.Space) : Frame (B.base s) (B.frame s) := by
  have hh : Frame B.tiling.map B.tiling.frame :=
    ⟨B.tiling.smooth,B.tiling.field_frame,fun h => B.tiling.speed h⟩
  have he : B.frame s = conjugate B.d (B.origin s) B.tiling.frame := by
    funext g
    apply ContinuousLinearMap.ext
    intro v
    rw [frame,B.response_eq]
    change v+B.t • mat (rev B.d) (B.tiling.response (B.origin s * rot B.d g) (mat B.d v)) =
      mat (rev B.d) (mat B.d v + B.t • B.tiling.response (B.origin s * rot B.d g) (mat B.d v))
    rw [map_add,map_smul,mat_cancel]
  rw [B.based,he]
  exact based_frame _ _ hh

theorem bi (s : Lattice.Space) : Bi e (B.base s) (exp (2 * D.B * B.t)) := by
  rw [B.based]
  refine enlarge (based_bi _ _ (B.tiling.bilip (D.factor_one B.t) (fun _ => le_rfl))) ?_
  rw [Recipe.factor,abs_of_nonneg B.nonneg,add_comm]
  exact add_one_le_exp _

theorem jets (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (B : Block) (s : Lattice.Space), Jets n K (B.response s) := by
  obtain ⟨K,hK,b⟩ := Tiling.jets_response D n
  let k := 2^n * 1 * (2^n * ((2^n * (1:ℝ))^n * K) * 1)
  refine ⟨max 1 k,le_max_left _ _,fun B s => ?_⟩
  rw [B.response_eq]
  exact (Turn.jets _ _ B.tiling.field_response (b _)).mono (le_max_right _ _)

end Block

end QINilpotent.PaperI.Examples.Pulse
