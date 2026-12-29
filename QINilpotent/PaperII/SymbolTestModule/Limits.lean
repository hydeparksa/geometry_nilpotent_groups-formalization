module

public import QINilpotent.PaperII.SymbolTestModule.Factor

/-! Joint closure of the symbol equations. Algebraic extension of the limit
functional is enough, with no bound on the auxiliary functionals. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open FiniteType

variable {V C M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommMonoid C] [Module ℝ C] [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : V →ₗ[ℝ] End ℂ M} {u : C →ₗ[ℝ] M}
    {ξ : V →ₗ[ℝ] ℂ} {w : C →ₗ[ℝ] ℂ}

variable {ι : Type*} {p : Filter ι} [p.NeBot]

/-- Every converging family has its prescribed limit. Values on divergent
families will play no role. -/
theorem limit_extension (p : Filter ι) [p.NeBot] :
    ∃ ℓ : Dual ℂ (ι → ℂ), ∀ (f : ι → ℂ) a, Tendsto f p (𝓝 a) → ℓ f = a := by
  let G : Submodule ℂ ((ι → ℂ) × ℂ) := {
    carrier := {t | Tendsto t.1 p (𝓝 t.2)}
    add_mem' := fun {_ _} a b => Tendsto.add a b
    zero_mem' := tendsto_const_nhds
    smul_mem' := fun _ _ a => tendsto_const_nhds.smul a }
  let f := (LinearMap.fst ℂ (ι → ℂ) ℂ).comp G.subtype
  let g := (LinearMap.snd ℂ (ι → ℂ) ℂ).comp G.subtype
  have k : f.ker ≤ g.ker := by
    intro x h
    have H : Tendsto (f x) p (𝓝 (g x)) := x.2
    rw [show f x = 0 from h] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  obtain ⟨ℓ,q⟩ := factor k
  exact ⟨ℓ,fun t a h => q ⟨(t,a),h⟩⟩

theorem Character.limit {a : ι → V →ₗ[ℝ] ℂ} {b : ι → C →ₗ[ℝ] ℂ}
    (h : ∀ i, Character X u (a i) (b i))
    (ha : ∀ v, Tendsto (fun i => a i v) p (𝓝 (ξ v)))
    (hb : ∀ z, Tendsto (fun i => b i z) p (𝓝 (w z))) :
    Character X u ξ w := by
  intro n
  choose χ e using fun i => h i n
  obtain ⟨ℓ,t⟩ := limit_extension p
  refine ⟨ℓ.comp (LinearMap.pi χ),fun l hl z => ?_⟩
  apply t
  have prod (v : List V) :
      Tendsto (fun i => (v.map (a i)).prod) p (𝓝 (v.map ξ).prod) := by
    induction v with
    | nil => exact tendsto_const_nhds
    | cons x v ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (ha x).mul ih
  change Tendsto (fun i => χ i (word X l (u z))) _ _
  simpa only [e _ l hl] using (prod l).mul (hb z)

end SymbolTest

end QINilpotent.PaperII
