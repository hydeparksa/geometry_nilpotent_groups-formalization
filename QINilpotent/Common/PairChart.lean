module

public import QINilpotent.Common.Subalgebra

/-! Products of exponential charts. Passing to the product allows
the integration lemma to be applied to graphs and congruences. -/
@[expose] public section
namespace QINilpotent
open scoped ContDiff

variable {G H L M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {c : ℕ}

namespace CentralFiltration
variable (C : CentralFiltration e c) (D : CentralFiltration d c)

include C D in
theorem smooth_pair : ContDiff ℝ ∞ (fun z : (L × M) × (L × M) =>
    (e.product (z.1.1,z.2.1),d.product (z.1.2,z.2.2))) :=
  (C.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd.fst)).prodMk
    (D.smooth.comp (contDiff_fst.snd.prodMk contDiff_snd.snd))

def pairChart : ExpChart (G × H) (L × M) where
  exp := e.exp.prodCongr d.exp
  zero := Prod.ext e.zero d.zero
  line x s t := Prod.ext (e.line _ s t) (d.line _ s t)
  smooth := (C.smooth_pair D).differentiable (by simp) _

theorem pair_product (x y : L × M) :
    (C.pairChart D).product (x,y) = (e.product (x.1,y.1),d.product (x.2,y.2)) := rfl

theorem pair_ad (x y : L × M) :
    (C.pairChart D).ad x y = (e.ad x.1 y.1,d.ad x.2 y.2) := by
  let f := MonoidHom.fst G H
  let g := MonoidHom.snd G H
  have law : ContDiff ℝ ∞ (C.pairChart D).product := C.smooth_pair D
  have a (v : L × M) : (C.pairChart D).logHom e f continuous_fst v = v.1 :=
    e.exp.symm_apply_apply _
  have b (v : L × M) : (C.pairChart D).logHom d g continuous_snd v = v.2 :=
    d.exp.symm_apply_apply _
  have u := ExpChart.logHom_ad law C.smooth f continuous_fst x y
  have v := ExpChart.logHom_ad law D.smooth g continuous_snd x y
  simp only [a] at u
  simp only [b] at v
  exact Prod.ext u v

noncomputable def pair : CentralFiltration (C.pairChart D) c where
  smooth := C.smooth_pair D
  stage n := (C.stage n).prod (D.stage n)
  start := by rw [C.start,D.start,Submodule.prod_top]
  stop := by rw [C.stop,D.stop,Submodule.prod_bot]
  nested _ _ h := Submodule.prod_mono (C.nested h) (D.nested h)
  lower := by
    intro x p y hy
    rw [pair_ad]
    exact ⟨C.lower _ hy.1,D.lower _ hy.2⟩

end CentralFiltration
end QINilpotent
