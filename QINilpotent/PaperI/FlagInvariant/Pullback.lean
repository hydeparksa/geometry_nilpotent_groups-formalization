module

public import QINilpotent.PaperI.FlagLimit.Half

/-! The pullback of a detected filtration by any symmetry is again detected at the same parameter. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {t : Triple V Z} {θ : ℝ}

def Height.pull (b : Height V) (g : V ≃ₗ[ℝ] V) : Height V where
  val x := b.val (g x)
  finite := b.finite.subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _)
  top _ := b.top _
  zero := by rw [map_zero,b.zero]
  add x y := by rw [map_add]; exact b.add _ _
  scale c x := by rw [map_smul]; exact b.scale _ _

def Asymmetric.pull (d : Asymmetric t θ) {g : V ≃ₗ[ℝ] V} (h : Symmetry t g) :
    Asymmetric t θ where
  pos := d.pos
  lt := d.lt
  b := d.b.pull g
  positive _ := d.positive _
  upper := fun {x y z} n => d.upper (mt (h x y z).mp n)
  detect x l := by
    obtain ⟨u,v,n,e⟩ := d.detect (g x) l
    obtain ⟨y,rfl⟩ := g.surjective u
    obtain ⟨z,rfl⟩ := g.surjective v
    exact ⟨y,z,mt (h _ _ _).mpr n,e⟩

theorem Asymmetric.pull_level (d : Asymmetric t θ) {g : V ≃ₗ[ℝ] V} (h : Symmetry t g)
    {r : ℝ} (a : r ≤ 1) : (d.b.level r a).comap g.toLinearMap ∈ possible t :=
  ⟨(d.pull h).balance,r,a,rfl⟩

theorem comap_rank (S : Submodule ℝ V) (g : V ≃ₗ[ℝ] V) :
    finrank ℝ (S.comap g.toLinearMap) = finrank ℝ S := by
  rw [Submodule.comap_equiv_eq_map_symm]
  exact (S.equivMapOfInjective g.symm.toLinearMap g.symm.injective).finrank_eq.symm

end QINilpotent.PaperI.Flag
