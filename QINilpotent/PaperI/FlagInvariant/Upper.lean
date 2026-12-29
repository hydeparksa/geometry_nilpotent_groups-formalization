module

public import QINilpotent.PaperI.FlagInvariant.Connected

/-! Invariance passes from prelimit levels to the coarser limiting flag, including the infinitesimal version needed in §8. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

theorem preserve_high (L : V →ₗ[ℝ] V)
    (h : ∀ i, f.d.b.val (f.e i) ≤ f.d.b.val (L (f.e i))) (r : ℚ) :
    f.high r ≤ (f.high r).comap L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,m,rfl⟩
  apply f.high_mem.mpr
  intro j n
  exact le_trans m (f.weight_mono ((h i).trans (f.fits _ j n)))

theorem invariant [FiniteDimensional ℝ V] (r : ℚ) : Invariant t (f.high r) := by
  intro g h x
  have a : f.high r = (f.high r).comap g.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq
      (f.preserve_high g.toLinearMap (fun i => (f.inv g h (f.e i)).ge) r)
      (comap_rank (f.high r) g).symm
  exact show x ∈ (f.high r).comap g.toLinearMap ↔ x ∈ f.high r from by rw [← a]

theorem infinitesimal [Fintype ι] (L : V →ₗ[ℝ] V)
    (h : ∀ x y z, f.leading.T x y z = 0 →
      f.leading.T (L x) y z + f.leading.T x (L y) z + f.leading.T x y (L z) = 0)
    (r : ℚ) : f.high r ≤ (f.high r).comap L := by
  apply f.preserve_high
  apply f.leadingScale.balance.largest_drop f.fits (fun i => L (f.e i))
  intro i j k d
  exact h _ _ _ (f.leadingScale.balance.above d)

variable [FiniteDimensional ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V]

theorem connected_high {C : Set (V → V)} (c : IsPreconnected C) (i : id ∈ C)
    (s : C ⊆ symmetries f.leading) {g : V ≃ₗ[ℝ] V} (h : ⇑g ∈ C) (r : ℚ) :
    (f.high r).comap g.toLinearMap = f.high r := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ (comap_rank _ _).symm
  apply f.preserve_high
  intro j
  let R := f.d.b.level (f.d.b.val (f.e j)) (f.d.b.top _)
  have e : R.comap g.toLinearMap = R :=
    f.leadingScale.connected_level (f.d.b.top (f.e j)) c i s h
  exact (show f.e j ∈ R.comap g.toLinearMap from e.ge (f.d.b.mem_level.mpr le_rfl))

end Frame

end QINilpotent.PaperI.Flag
