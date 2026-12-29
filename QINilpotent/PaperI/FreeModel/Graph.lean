module

public import QINilpotent.PaperI.FreeModel.Maximum

/-! The diagonal marking in a product projects onto the first generated
algebra. If this already has maximal dimension, the projection is an
isomorphism. Its inverse gives the graph of the required map. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
variable {H M : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M}

theorem graph (N : Submodule ℝ (L × M)) (full : N.map (LinearMap.fst ℝ L M) = ⊤)
    (bound : finrank ℝ N ≤ finrank ℝ L) :
    ∃ A : L →ₗ[ℝ] M, ∀ x y, (x,y) ∈ N ↔ A x = y := by
  let p := (LinearMap.fst ℝ L M).comp N.subtype
  have surj : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_comp,Submodule.range_subtype,full]
  have dims := bound.antisymm (LinearMap.finrank_le_finrank_of_surjective surj)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr surj
  let B := LinearEquiv.ofBijective p ⟨inj,surj⟩
  let A := (LinearMap.snd ℝ L M).comp (N.subtype.comp B.symm.toLinearMap)
  refine ⟨A,fun x y => ?_⟩
  constructor
  · intro h
    have eq : B.symm x = (⟨(x,y),h⟩ : N) := B.injective (B.apply_symm_apply x)
    exact congrArg (fun z : N => z.val.2) eq
  · rintro rfl
    have eq : (B.symm x).val = (x,A x) := Prod.ext (B.apply_symm_apply x) rfl
    exact eq ▸ (B.symm x).property

theorem graph_marking (C : CentralFiltration e c) (D : CentralFiltration d c)
    (gen : algebraSpan e i = ⊤) (max : Maximal V c (finrank ℝ L)) (j : V →ₗ[ℝ] M) :
    ∃ A : L →ₗ[ℝ] M, (∀ v, A (i v) = j v) ∧
      ∀ x y, A (e.product (x,y)) = d.product (A x,A y) := by
  let N := algebraSpan (C.pairChart D) (i.prod j)
  have full : N.map (LinearMap.fst ℝ L M) = ⊤ := by
    rw [← gen]
    exact map_span _ (fun _ => rfl) (fun x y => congrArg Prod.fst (C.pair_ad D x y))
  obtain ⟨A,hA⟩ := graph N full (max.bound (C.pair D) (i.prod j))
  refine ⟨A,fun v => (hA _ _).mp (mem_algebraSpan (mem_first_stratum _ (i.prod j) v)),?_⟩
  intro x y
  have closed : (C.pairChart D).closedUnder N := closed_algebraSpan (C.pair D).smooth
  exact (hA _ _).mp ((C.pair D).product_mem closed ((hA x _).mpr rfl) ((hA y _).mpr rfl))

end QINilpotent.PaperI.Geometry.Free
