module

public import QINilpotent.PaperI.Families.Product

/-! A fixed finite list of exponential lines can be tested in a finite product. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable {U V : Submodule ℝ (I → L)}
variable [FiniteDimensional ℝ L]
variable {S : Subgroup (I → G)} {x y : I → L}

def Lines (e : ExpChart G L) (S : Subgroup (I → G)) (x : I → L) :=
  ∀ a : ℝ, (fun i => e.exp (a • x i)) ∈ S

def restrictGroup (G : Type*) [Group G] (t : Finset I) : (I → G) →* (t → G) where
  toFun g i := g i.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem transfer {s : Set (I → L)} (hs : s.Finite) (h : ∀ x ∈ s, Lines e S x)
    {g : I → G} (test : ∀ (t : Finset I) (T : Subgroup (t → G)),
      (∀ x ∈ s, (fun i : t => x i.val) ∈ (chart t C).directions T) →
      (fun i : t => g i.val) ∈ T) : g ∈ S := by
  let z : I → L := fun i => e.exp.symm (g i)
  obtain ⟨V,hV,le,hb⟩ := finite_hull C (Submodule.fg_span (R := ℝ) (hs.insert z))
  have hz : z ∈ V := le (Submodule.subset_span (mem_insert z s))
  obtain ⟨t,ht⟩ := samples hV
  let T := (S ⊓ group C hV hb).map (restrictGroup G t)
  have he (x) (hx : x ∈ s) : (fun i : t => x i.val) ∈ (chart t C).directions T := by
    have mem : x ∈ V := le (Submodule.subset_span (mem_insert_of_mem _ hx))
    apply ExpChart.mem_directions
    intro a
    refine ⟨_,⟨h _ hx a,?_⟩,rfl⟩
    exact (mem_group C hV hb (a • x)).mpr (V.smul_mem a mem)
  obtain ⟨k,⟨hk,hm⟩,eq⟩ := test t T he
  have hh : (fun i => e.exp.symm (k i)) = z :=
    ht hm hz (fun i hi => congrArg e.exp.symm (congrFun eq ⟨i,hi⟩))
  have ek : k = g := funext fun i => e.exp.symm.injective (congrFun hh i)
  rwa [← ek]

end QINilpotent.PaperI.Families
