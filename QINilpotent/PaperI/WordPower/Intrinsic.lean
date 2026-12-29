module

public import QINilpotent.PaperI.WordPower.Balls

/-! Transfer to the intrinsic length of the exponential subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) {a b : ℝ}
variable {D : Subgroup G} {U : Submodule ℝ L} (m : e.matches D U) (d : Length D w)

include d in
omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem Length.subgroup : Length (⊤ : Subgroup D) (fun g => w g.val) where
  one p hp ht := d.one p hp ht
  inv g _ p hp ht := d.inv g.property p hp ht
  mul g _ k _ p hp ht := d.mul g.property k.property p hp ht

include C d m

theorem Length.powers {gate : ℝ → Prop}
    (raw : ∀ X ∈ U, ∃ a : ℝ, 0 ≤ a ∧ gate a ∧ RayPower e w X a) :
    ∃ a : ℝ, 0 ≤ a ∧ gate a ∧ PowerOn D w a := by
  obtain ⟨Q⟩ := split_exists (restrict C m)
  exact Q.word_power d.subgroup (gate := gate) fun X => raw X.val X.property

theorem Length.intrinsic (ha : 0 ≤ a) (raw : ∀ X ∈ U, RayPower e w X a) :
    PowerOn D w a := by
  obtain ⟨_,_,rfl,h⟩ := d.powers (C := C) m (gate := fun b => a = b)
    (fun X hX => ⟨a,ha,rfl,raw X hX⟩)
  exact h

theorem Length.strict (raw : ∀ X ∈ U, RayGain e w X) : GainOn D w :=
  d.powers (C := C) m (gate := fun b => b < 1) raw

omit C d m in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem PowerOn.ray {X : L} (m : e.matches D U) (hx : X ∈ U) (ha : 0 ≤ a)
    (h : PowerOn D w a) : RayPower e w X a := by
  let f (t : ℝ) : D := ⟨e.exp (t • X),(m _).mpr (U.smul_mem t hx)⟩
  have hc : Continuous f := (e.exp.continuous.comp
    (continuous_id.smul continuous_const)).subtype_mk _
  obtain ⟨K,hK,hh⟩ := h _ (isCompact_Icc.image hc : IsCompact (f '' Icc (-1) 1))
  refine ⟨_,hK.scale (by positivity : 0 ≤ (2:ℝ)^a),fun r hr t ht p hp he => ?_⟩
  have hr' : 0 < r := by linarith
  have hl := Nat.le_ceil r
  have hn := hr'.trans_le hl
  have mem : t / ⌈r⌉₊ ∈ Icc (-1:ℝ) 1 := by
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hn]
    exact (div_le_one hn).mpr (ht.trans hl)
  have heq : (↑(f (t / ⌈r⌉₊) ^ ⌈r⌉₊) : G) = e.exp (t • X) := by
    rw [Subgroup.coe_pow]
    change e.exp _ ^ _ = _
    rw [e.nat_pow,smul_smul,mul_div_cancel₀ _ hn.ne']
  have hb := hh ⌈r⌉₊ (by exact_mod_cast hr.trans hl) _
    (Set.pow_mem_pow (mem_image_of_mem f mem)) p hp he
  dsimp only at hb
  rw [heq] at hb
  have hu : (⌈r⌉₊ : ℝ) ≤ 2*r := by linarith [Nat.ceil_lt_add_one hr'.le]
  refine hb.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le hu ha)
    (hK.nonneg p)).trans ?_)
  rw [Real.mul_rpow (by norm_num) hr'.le,← mul_assoc,mul_comm (K p)]

end QINilpotent.PaperI.Scaling
