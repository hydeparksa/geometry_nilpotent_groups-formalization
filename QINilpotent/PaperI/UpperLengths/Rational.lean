module

public import QINilpotent.PaperI.UpperLengths.Minimum
public import QINilpotent.PaperI.TraceHeat.Input

/-! Clearing the two denominators of the actual list with a common spatial unit. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {δ γ t : ℝ}

def spatialAxes [Fintype ι] : Finset (Axis ι κ Λ) :=
  Finset.univ.map ⟨fun i => .space (some i),by intro i j h; simpa using h⟩

noncomputable def weights (a b : ℚ) : Axis ι κ Λ → ℕ
  | .space _ => a.den * b.den
  | .clock => a.den * b.den * 2
  | .upper _ => a.num.toNat * b.den
  | .lower _ => b.num.toNat * a.den

theorem realised_scale {a b : ℚ} (ha : (a:ℝ) = topLen δ t) (hb : (b:ℝ) = botLen δ t)
    (pa : 0 < (a:ℝ)) (pb : 0 < (b:ℝ)) (j : Axis ι κ Λ) :
    scale δ t j = ((a.den:ℝ)*b.den)⁻¹ * weights a b j := by
  have da : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have db : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  have na : (a.num.toNat:ℝ) = a.num := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_pos.mpr (Rat.cast_pos.mp pa)).le]
  have nb : (b.num.toNat:ℝ) = b.num := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_pos.mpr (Rat.cast_pos.mp pb)).le]
  cases j <;> simp only [scale,weights,←ha,←hb,Nat.cast_mul,Nat.cast_ofNat,na,nb,Rat.cast_def] <;>
    field_simp

structure IntegralList (ι κ Λ : Type) [Fintype ι] (δ t : ℝ) where
  T : Heat.Letters (Axis ι κ Λ)
  unit : ℝ
  pos : 0 < unit
  lengths : ∀ j, scale δ t j = unit * T.weight j
  space : T.space = spatialAxes
  clock : T.clock = some .clock
  short : ∀ j, T.weight (.space j) = T.unit

theorem integral_list [Fintype ι] {d q : ℚ} (m : Margin γ d) (k : Range d q) :
    Nonempty (IntegralList ι κ Λ d q) := by
  let a := 1+q/2+d
  let b := 1+q/2-d/2
  have ha : (a:ℝ) = topLen d q := by unfold a topLen; push_cast; rfl
  have hb : (b:ℝ) = botLen d q := by unfold b botLen; push_cast; rfl
  obtain ⟨b₀,ba,_⟩ := m.bounds k
  have len := realised_scale (ι := ι) (κ := κ) (Λ := Λ) ha hb
    (ha.symm ▸ (b₀.trans ba)) (hb.symm ▸ b₀)
  have dp : 0 < ((a.den:ℝ)*b.den)⁻¹ := inv_pos.mpr (mul_pos
    (by exact_mod_cast a.den_pos) (by exact_mod_cast b.den_pos))
  refine ⟨⟨⟨weights a b,?_,_,Nat.mul_pos a.den_pos b.den_pos,spatialAxes,some .clock,?_,?_⟩,
    _,dp,len,rfl,rfl,fun _ => rfl⟩⟩
  · intro j
    have H := (m.limits k j).1
    rw [len j] at H
    exact_mod_cast pos_of_mul_pos_right H dp.le
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rfl
  rintro j e
  cases e
  rfl

end QINilpotent.PaperI.Upper
