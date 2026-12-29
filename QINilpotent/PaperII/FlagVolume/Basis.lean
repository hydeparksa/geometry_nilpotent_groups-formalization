module

public import QINilpotent.PaperII.FlagVolume.Closed

/-! A graded subspace has a homogeneous basis and is preserved by dilations. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}

omit [FiniteDimensional ℝ L] in
theorem Graded.internal (g : Graded H P) :
    DirectSum.IsInternal (fun j : Fin c => (stratum e i j).comap P.subtype) := by
  let R (j : Fin c) := stratum e i j
  let S (j : Fin c) := (R j).comap P.subtype
  have ind : iSupIndep R := H.independent.comp Fin.val_injective
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro j
    have le : (⨆ k, ⨆ _ : k ≠ j, S k) ≤ (⨆ k, ⨆ _ : k ≠ j, R k).comap P.subtype :=
      iSup₂_le fun k ne => Submodule.comap_mono (le_iSup₂ (f := fun a (_ : a ≠ j) => R a) k ne)
    exact Submodule.disjoint_def.mpr fun x hx hx' =>
      Subtype.ext (Submodule.disjoint_def.mp (ind j) x hx (le hx'))
  apply top_unique
  intro x _
  let f (j : Fin c) : P := ⟨H.layer j x,g j x x.property⟩
  have eq : ∑ j, f j = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (Fin.sum_univ_eq_sum_range (fun j => H.layer j x) c).trans (H.sum_layers x)
  rw [← eq]
  exact Submodule.sum_mem _ fun j _ => (le_iSup S j : S j ≤ _) (show f j ∈ S j from H.layer_mem _ _)

omit [FiniteDimensional ℝ L] in
theorem Graded.dilate (g : Graded H P) {r : ℝ} (hr : 0 < r) (hx : x ∈ P) :
    D.linear e r x ∈ P := by
  rw [← H.sum_layers x,map_sum]
  apply P.sum_mem
  intro j _
  rw [H.weight (H.layer_mem j x) hr]
  exact P.smul_mem _ (g j x hx)

theorem Graded.basis (g : Graded H P) (ne : P ≠ ⊥) :
    ∃ (n : ℕ) (u : Basis (Fin (n+1)) ℝ P) (d : Fin (n+1) → ℕ),
      ∀ a, (u a : L) ∈ stratum e i (d a) := by
  classical
  let J := Σ j : Fin c, Fin (finrank ℝ ((stratum e i j).comap P.subtype))
  let v : Basis J ℝ P := g.internal.collectedBasis (fun _ => Module.finBasis ℝ _)
  have h : finrank ℝ P ≠ 0 := by
    intro k
    exact ne (Submodule.finrank_eq_zero.mp k)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h
  let b : J ≃ Fin (n+1) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis v).symm.trans (hn.trans (Fintype.card_fin _).symm))
  refine ⟨n,v.reindex b,fun a => (b.symm a).1.val,fun a => ?_⟩
  rw [v.reindex_apply b]
  exact g.internal.collectedBasis_mem (fun _ => Module.finBasis ℝ _) (b.symm a)

end QINilpotent.PaperII.FlagVolume
