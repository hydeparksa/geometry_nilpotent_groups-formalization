module

public import QINilpotent.PaperI.ConeWeights.Critical

/-! A least occupied weight below one contradicts the character criterion at the complementary weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {M ι V Z : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {F : Components V Z M} {X : V → End ℂ M} {t : Triple V Z} {d : ℕ}
    (f : Flag.Frame t ι)

theorem samples_top [Finite ι] (sys : F.solves t X) (c : central X d)
    (fix : Frozen t F X) (l : Dual ℝ M) : sample F l ∈ f.layer 1 := by
  classical
  by_contra v
  rw [f.layer_mem] at v
  push Not at v
  obtain ⟨i,p,q⟩ := v
  let S := {j | ∃ m, f.e.repr (sample F m) j ≠ 0}
  have fin : S.Finite := Set.toFinite _
  obtain ⟨k,h,a⟩ := fin.toFinset.exists_min_image f.w
    ⟨i,fin.mem_toFinset.mpr ⟨l,p⟩⟩
  have lt := (a i (fin.mem_toFinset.mpr ⟨l,p⟩)).trans_lt
    (lt_of_le_of_ne (f.bounds i).2 q)
  have floor (m : Dual ℝ M) : sample F m ∈ f.high (f.w k) :=
    f.high_mem.mpr fun j n => a j (fin.mem_toFinset.mpr ⟨m,n⟩)
  obtain ⟨m,n⟩ := fin.mem_toFinset.mp h
  obtain ⟨j,r,e,z⟩ := least_test f n lt (floor m)
  let b := (2 - f.w k) / 2
  have eq : f.w k + b + b = 2 := by unfold b; ring
  have killed := critical f sys c fix eq lt floor
  rcases le_total b (f.w j) with u | u
  · exact z (fix _ (killed j u) m _)
  · apply z
    rw [t.skew,fix _ (killed r (by linarith)) m _,neg_zero]

noncomputable def aboveHalf : Submodule ℝ V :=
  Submodule.span ℝ (f.e '' {i | 1/2 < f.w i})

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem aboveHalf_eq : aboveHalf f = ⨆ s > (1/2 : ℚ), f.layer s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,h,rfl⟩
    exact (le_iSup₂ (f := fun s (_ : 1/2 < s) => f.layer s) (f.w i) h) (f.in_layer rfl)
  · refine iSup_le fun s => iSup_le fun h => ?_
    apply Submodule.span_mono
    exact Set.image_mono fun i m => h.trans_le (show f.w i = s from m).ge

theorem upper_powers [Finite ι] (sys : F.solves t X) (c : central X d)
    (fix : Frozen t F X) {x : V} (hx : x ∈ aboveHalf f) : PurePower F X x := by
  apply square_power sys
  intro l
  have full := samples_top f sys c fix l
  have ord (i) (m : f.e.repr x i ≠ 0) : 1/2 < f.w i :=
    f.e.mem_span_image.mp hx (Finsupp.mem_support_iff.mpr m)
  by_contra n
  obtain ⟨i,a,r⟩ := supported_test f.e ((t.T.flip x).flip (sample F l)) (x := x) n
  obtain ⟨j,b,u⟩ := supported_test f.e ((t.T (f.e i)).flip (sample F l)) (x := x) r
  exact u (f.above_two (f.in_layer rfl) (f.in_layer rfl) full (by linarith [ord i a,ord j b]))

end QINilpotent.PaperI.Cones
