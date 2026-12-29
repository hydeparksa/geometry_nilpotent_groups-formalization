module

public import QINilpotent.Common.PairChart

/-! The nonlinear part of the logarithmic product improves agreement
by one term of a central filtration. Apply the linearised product
formula to a subalgebra of the direct square. -/
@[expose] public section
namespace QINilpotent.CentralFiltration
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    [FiniteDimensional ℝ L]

include C in
theorem product_mod {N M : Submodule ℝ L} (h : e.closedUnder N)
    (hh : ∀ ⦃x⦄, x ∈ N → ∀ ⦃y⦄, y ∈ N → e.ad x y ∈ M)
    {x y : L} (hx : x ∈ N) (hy : y ∈ N) :
    e.product (x,y) - (x+y) ∈ M := by
  let z := fun t : ℝ => e.product (x,t • y)
  have cd : ContDiff ℝ ∞ z :=
    C.smooth.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have der (s : ℝ) : HasDerivAt z (deriv z s) s :=
    (cd.differentiable (by simp) _).hasDerivAt
  have stay (s : ℝ) : z s ∈ N := C.product_mem h hx (N.smul_mem s hy)
  have : IsClosed (N : Set L) := N.isClosed_of_finiteDimensional
  have tangent (s : ℝ) : deriv z s ∈ N := by
    have eq : N.mkQL ∘ z = fun _ => 0 :=
      funext fun t => (Submodule.Quotient.mk_eq_zero _).mpr (stay t)
    have d := N.mkQL.hasFDerivAt.comp_hasDerivAt s (der s)
    rw [eq] at d
    exact (Submodule.Quotient.mk_eq_zero _).mp (d.unique (hasDerivAt_const _ _))
  have diff (s : ℝ) : deriv z s - y ∈ M := by
    have v : e.dexp (z s) (deriv z s) = y := ExpChart.dexp_product C.smooth x y s
    have a := C.dexp_mod h hh (stay s) (tangent s)
    rw [v,← M.neg_mem_iff,neg_sub] at a
    exact a
  have d (s : ℝ) : HasDerivAt (fun t => z t - t • y) (deriv z s - y) s := by
    simpa using (der s).fun_sub ((hasDerivAt_id' s).smul_const y)
  have a := derivative_mem_submodule d diff 1
  have unit : z 0 = x := by simp [z,ExpChart.product,e.zero]
  rw [unit,one_smul,zero_smul,sub_zero,sub_sub,add_comm y x] at a
  simpa only [z,one_smul] using a

theorem product_error {j : ℕ} {a b x y : L}
    (ha : a-b ∈ C.stage j) (hx : x-y ∈ C.stage j) :
    (e.product (a,x) - (a+x)) - (e.product (b,y) - (b+y)) ∈ C.stage (j+1) := by
  let R (k : ℕ) := (C.stage k).comap (LinearMap.fst ℝ L L - LinearMap.snd ℝ L L)
  have hh : ∀ ⦃u⦄, u ∈ R j → ∀ ⦃v⦄, v ∈ R j → (C.pairChart C).ad u v ∈ R (j+1) := by
    rintro ⟨u,v⟩ hu ⟨s,t⟩ hs
    rw [pair_ad]
    change e.ad u s - e.ad v t ∈ C.stage (j+1)
    have le := Submodule.sub_mem _ (C.lower u (show s-t ∈ C.stage j from hs))
      (C.lower t (show u-v ∈ C.stage j from hu))
    rw [map_sub,map_sub,ExpChart.ad_skew C.smooth t u,ExpChart.ad_skew C.smooth t v] at le
    convert le using 1
    abel
  have sub : R (j+1) ≤ R j := Submodule.comap_mono (C.nested (Nat.le_succ j))
  exact (C.pair C).product_mod (fun _ hu _ hv => sub (hh hu hv)) hh
    (x := (a,b)) (y := (x,y)) ha hx

end QINilpotent.CentralFiltration
