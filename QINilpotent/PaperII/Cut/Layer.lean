module

public import QINilpotent.PaperII.Cut.Bracket

/-! Spectral subspaces are graded. The extension respects each
Carnot layer and hence its projection. -/
@[expose] public section
namespace QINilpotent.PaperII.Cut
open Module Filter Topology Set Metric Variation Adapted Homology Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : L} {r s : ℝ} {S R : Set ℝ} {P Q U M : Submodule ℝ L}
    {E : Submodule ℝ V} {v w : V}

theorem layer_comm (m : Realises H a A) (j : ℕ) (x : L) :
    A (H.layer j x) = H.layer j (A x) := by
  induction x using H.layer_induction with
  | zero => simp
  | add y z h k => rw [map_add,map_add,map_add,map_add,h,k]
  | mem k y hy =>
    have h : A y ∈ stratum e i k := (lifts m).graded _ _ hy
    by_cases t : k = j
    · rw [← t,H.layer_eq hy,H.layer_eq h]
    rw [H.layer_zero t hy,H.layer_zero t h,map_zero]

theorem graded_eig (m : Realises H a A) (r : ℝ) : FlagVolume.Graded H (eig A r) := by
  intro j x hx
  rw [mem_eig,layer_comm m,mem_eig.mp hx,map_smul]

theorem graded_band (m : Realises H a A) (S : Set ℝ) : FlagVolume.Graded H (band A S) := by
  intro j x hx
  refine band_induction (motive := fun x => H.layer j x ∈ band A S) hx ?_ (by simp) ?_
  · exact fun r hr _ h => in_band hr (graded_eig m r j _ h)
  · intro y z hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

theorem graded_sup (p : FlagVolume.Graded H P) (q : FlagVolume.Graded H Q) :
    FlagVolume.Graded H (P ⊔ Q) := by
  intro j x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (p j _ hy) (q j _ hz)

theorem graded_sub (H : Stratified e D i c) (h : P ≤ stratum e i n) : FlagVolume.Graded H P := by
  intro j x hx
  by_cases t : n = j
  · rw [← t,H.layer_eq (h hx)]; exact hx
  rw [H.layer_zero t (h hx)]
  exact P.zero_mem

theorem first_higher (H : Stratified e D i c) (h : n ≠ 0) (m : x ∈ stratum e i n) :
    H.first x = 0 := by
  apply H.injective
  rw [H.incl_first,H.layer_zero h m,map_zero]

end QINilpotent.PaperII.Cut
