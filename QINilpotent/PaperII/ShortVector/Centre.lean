module

public import QINilpotent.PaperII.ShortVector.Algebra

/-! Both parts of the matrix pair have no fixed vector. A single coroot calculation rules out trivial action on either summand. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set RankOne OrthogonalModel PeriodicModel
open scoped RealInnerProductSpace InnerProduct

namespace PairModel
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] {P : Pair ℝ W} {a b z : W}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {r : ℝ}

variable (f : Frame P U r) (s : SimpleEven P) (t : r ≠ 0) {u : U} (l : ‖u‖ = 1)
include f t l

theorem weight_ne : ⁅⁅f.R u,f.F u⁆,f.p⁆ ≠ 0 := by
  rw [f.weight,real_inner_self_eq_norm_sq,l,one_pow,one_mul]
  exact smul_ne_zero t f.live

theorem mixed_ne : ⁅⁅f.R u,f.F u⁆,f.F u⁆ ≠ 0 := by
  have n : f.F u ≠ 0 := fun h => weight_ne f t l (by rw [h,lie_zero,zero_lie])
  rw [f.mixed,mixedParameter_same u l,map_smul]
  exact smul_ne_zero (by norm_num) n

include s in
theorem even_zero (m : a ∈ P.k) (g : ∀ X ∈ P.k, ⁅X,a⁆ = 0) : a = 0 := by
  by_contra v
  have eq := s (P.k ⊓ commutant P.k) inf_le_left
    (fun X h Y e => by rw [show ⁅X,Y⁆ = 0 from e.2 X h]; exact Submodule.zero_mem _)
    ((Submodule.ne_bot_iff _).mpr ⟨a,⟨m,g⟩,v⟩)
  exact mixed_ne f t l ((eq (f.low u)).2 _ (P.kk (f.high u) (f.low u)))

theorem odd_zero (m : b ∈ P.P) (g : ∀ X ∈ P.k, ⁅X,b⁆ = 0) : b = 0 := by
  by_contra v
  have eq := P.simple (P.P ⊓ commutant P.k) inf_le_left
    (fun X h Y e => by rw [show ⁅X,Y⁆ = 0 from e.2 X h]; exact Submodule.zero_mem _)
    ((Submodule.ne_bot_iff _).mpr ⟨b,⟨m,g⟩,v⟩)
  exact weight_ne f t l ((eq f.highest).2 _ (P.kk (f.high u) (f.low u)))

include s in
theorem zero (m : z ∈ algebra P) (g : ∀ X ∈ P.k, ⁅X,z⁆ = 0) : z = 0 := by
  obtain ⟨a,p,b,q,rfl⟩ := Submodule.mem_sup.mp m
  have v (X) (h : X ∈ P.k) := separate (P.kk h p) (P.kp h q) ((lie_add X a b).symm.trans (g X h))
  rw [even_zero f s t l p (fun X h => (v X h).1),odd_zero f t l q (fun X h => (v X h).2),zero_add]

end PairModel

end QINilpotent.PaperII.Short
