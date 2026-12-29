module

public import QINilpotent.PaperI.StationaryVelocity.Metric
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Paper I §§2,18. A maximal separated set covers the group. Every translate of one compact window meets uniformly few sites. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G : Type*} [Group G] {U : Set G}

theorem separated (one : 1 ∈ U) (symm : ∀ y ∈ U, y⁻¹ ∈ U) :
    ∃ S : Set G, S.Pairwise (fun x y => x⁻¹*y ∉ U) ∧ ∀ x, ∃ y ∈ S, y⁻¹*x ∈ U := by
  obtain ⟨S,hS,max⟩ := zorn_subset {T : Set G | T.Pairwise (fun x y => x⁻¹*y ∉ U)}
    (fun s sub ch => ⟨⋃₀ s,(Set.pairwise_sUnion ch.directedOn).mpr (fun t ht => sub ht),
      fun t ht => Set.subset_sUnion_of_mem ht⟩)
  refine ⟨S,hS,fun x => ?_⟩
  by_contra! h
  have add : (insert x S).Pairwise (fun x y => x⁻¹*y ∉ U) :=
    Set.Pairwise.insert hS fun y hy _ => ⟨fun hxy => h y hy
      (by simpa only [mul_inv_rev,inv_inv] using symm _ hxy),h y hy⟩
  exact h x (max add (subset_insert _ _) (mem_insert _ _)) (by rwa [inv_mul_cancel])

variable [TopologicalSpace G] [IsTopologicalGroup G] {S W : Set G}

theorem cover_patches (hU : U ∈ 𝓝 (1:G)) (hW : IsCompact W) :
    ∃ (I : Finset G) (V : G → Set G), W ⊆ ⋃ x ∈ I, V x ∧
      ∀ a, ∀ x ∈ V a, ∀ y ∈ V a, x⁻¹*y ∈ U := by
  have h (x : G) : ∃ T ∈ 𝓝 x, ∀ z ∈ T, ∀ y ∈ T, z⁻¹*y ∈ U := by
    have hc : Continuous (fun z : G × G => z.1⁻¹ * z.2) := by fun_prop
    have hv := (hc.tendsto (x,x)).eventually (show ∀ᶠ z in 𝓝 (x⁻¹*x), z ∈ U by
      rwa [inv_mul_cancel])
    rw [nhds_prod_eq] at hv
    obtain ⟨A,hA,B,hB,sub⟩ := Filter.mem_prod_iff.mp hv
    exact ⟨A ∩ B,inter_mem hA hB,fun _ hz _ hy => sub (a := (_, _)) ⟨hz.1,hy.2⟩⟩
  choose V hV hh using h
  obtain ⟨I,_,sub⟩ := hW.elim_nhds_subcover V (fun _ _ => hV _)
  exact ⟨I,V,sub,hh⟩

theorem packing (hU : U ∈ 𝓝 (1:G)) (hW : IsCompact W)
    (sep : S.Pairwise (fun x y => x⁻¹*y ∉ U)) :
    ∃ n : ℕ, ∀ x : G, ∃ t : Finset G, t.card ≤ n ∧
      ∀ y, y ∈ t ↔ y ∈ S ∧ x⁻¹*y ∈ W := by
  classical
  obtain ⟨I,V,sub,hh⟩ := cover_patches hU hW
  refine ⟨I.card,fun x => ?_⟩
  let T := {y : G | y ∈ S ∧ x⁻¹*y ∈ W}
  have cover (y : G) (hy : y ∈ T) : ∃ a ∈ I, x⁻¹*y ∈ V a := by
    obtain ⟨a,ha,he⟩ := Set.mem_iUnion₂.mp (sub hy.2)
    exact ⟨a,ha,he⟩
  choose! f hf h using cover
  have maps : MapsTo f T I := fun _ hy => hf _ hy
  have inj : InjOn f T := by
    intro a ha b hb he
    by_contra ne
    apply sep ha.1 hb.1 ne
    have eq := hh (f a) _ (h a ha) _ (show x⁻¹*b ∈ V (f a) by rw [he]; exact h b hb)
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using eq
  have fin := Set.Finite.of_injOn maps inj I.finite_toSet
  refine ⟨fin.toFinset,Finset.card_le_card_of_injOn f ?_ ?_,
    fun _ => fin.mem_toFinset⟩
  · simpa only [Set.Finite.coe_toFinset] using maps
  simpa only [Set.Finite.coe_toFinset] using inj

end QINilpotent.PaperI.Hull
