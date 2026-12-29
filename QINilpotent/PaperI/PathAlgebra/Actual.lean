module

public import QINilpotent.PaperI.PathAlgebra.Law

/-! The truncated law holds modulo the intrinsic fifth term for the actual product in any ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {d : ExpChart G H} {c : ℕ} (D : CentralFiltration d c)

attribute [local instance] Submodule.isClosed_of_finiteDimensional

theorem product_at :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (N : LieIdeal ℝ H) {x y : H}, x ∈ N → y ∈ N → ProductAt N x y (d.product (x,y)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ N x y hx hy
  let A := N.toSubmodule
  let Z := (fifth N).toSubmodule
  have stable : d.ideal A := fun _ _ hw => N.lie_mem hw
  have m : d.matches (D.subgroup stable.closedUnder) A := D.exp_mem stable.closedUnder
  let l := m.restrict D.smooth
  let p := (Z.mkQ.comp A.subtype).toContinuousLinearMap
  have br (a b : A) : (l.ad a b).val = ⁅a.val,b.val⁆ := m.restrict_ad D.smooth a b
  have kill (a b c e f : A) : p (l.ad a (l.ad b (l.ad c (l.ad e f)))) = 0 := by
    change Z.mkQ (l.ad a (l.ad b (l.ad c (l.ad e f)))).val = 0
    rw [br,br,br,br]
    exact (Submodule.Quotient.mk_eq_zero Z).mpr
      (lie_mem_lie a.property (lie_mem_lie b.property (lie_mem_lie c.property
        (lie_mem_lie e.property f.property))))
  let X : A := ⟨x,hx⟩
  let Y : A := ⟨y,hy⟩
  have he := product_four (m.restrict_smooth D.smooth) p kill X Y
  have hp (v : A) : p v = Z.mkQ v.val := rfl
  have hm : (l.product (X,Y)).val = d.product (x,y) := rfl
  dsimp only [l] at hm br
  simp only [hp,hm,br,show X.val = x from rfl,show Y.val = y from rfl] at he
  apply (Submodule.Quotient.mk_eq_zero Z).mp
  change Z.mkQ (d.product (x,y) - fourthLaw x y) = 0
  rw [map_sub,sub_eq_zero,he]
  simp only [fourthLaw,map_sub,map_add,map_smul]

end QINilpotent.PaperI.Detection
