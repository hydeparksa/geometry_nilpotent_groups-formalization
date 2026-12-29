module

public import QINilpotent.PaperII.ShortAtoms.Formula
public import QINilpotent.PaperII.ShortWeights.Derivative

/-! Signed measures on finite fibres. Contributions with the same readings are collected before testing by a variable coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Area Crossing
variable {G ι : Type*} {a : ι → G → ℂ} {p : ι → Prop}
    {f g : G → ℂ} {W : Set G} {x y : G}
variable {L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {D : Dilations G} {F : G → G} {b : G → ℂ}

noncomputable def mass (e : ExpChart G L) (D : Dilations G) (F : G → G) (b : G → ℂ) :=
  fibreSum e D F univ b

theorem mass_congr (q : ∀ x, F x = y → f x = g x) :
    mass e D F f y = mass e D F g y := by
  refine tsum_congr fun x => ?_
  dsimp only
  rw [q _ x.property.2]

theorem mass_zero (q : ∀ x, F x = y → b x = 0) : mass e D F b y = 0 := by
  refine Eq.trans (mass_congr (g := fun _ => 0) q) ?_
  simp only [mass,fibreSum,Area.total,smul_zero,tsum_zero]

theorem mass_add (h : (preimages F univ y).Finite) :
    mass e D F (fun x => f x + g x) y = mass e D F f y + mass e D F g y := by
  let : Fintype (preimages F univ y) := h.fintype
  simp only [mass,fibreSum,Area.total,tsum_fintype,smul_add,Finset.sum_add_distrib]

theorem mass_scale (h : (preimages F univ y).Finite) {c : ℂ} :
    mass e D F (fun x => c * f x) y = c * mass e D F f y := by
  let : Fintype (preimages F univ y) := h.fintype
  simp only [mass,fibreSum,Area.total,tsum_fintype,← mul_smul_comm,Finset.mul_sum]

noncomputable def mask (a : ι → G → ℂ) (p : ι → Prop) (x : G) : G → ℂ := by
  classical
  exact fun z => if Level a p z x then 1 else 0

omit [Group G] [MetricSpace G] in
theorem mask_eq (h : Level a p y x) : mask a p x y = 1 := by simp [mask,h]
omit [Group G] [MetricSpace G] in
theorem mask_ne (h : ¬Level a p y x) : mask a p x y = 0 := by simp [mask,h]

omit [Group G] [MetricSpace G] in
theorem mask_respects {z : G} (h : Level a p x y) : mask a p z x = mask a p z y := by
  by_cases d : Level a p x z
  · rw [mask_eq d,mask_eq (h.symm.trans d)]
  rw [mask_ne d,mask_ne (fun q => d (h.trans q))]

noncomputable def aggregate (e : ExpChart G L) (D : Dilations G) (F : G → G)
    (b : G → ℂ) (a : ι → G → ℂ) (p : ι → Prop) (x : G) :=
  mass e D F (fun z => b z * mask a p x z)

theorem aggregate_nonzero (h : aggregate e D F b a p x y ≠ 0) :
    ∃ z, F z = y ∧ Level a p z x := by
  by_contra! v
  apply h
  refine mass_zero fun z hz => ?_
  rw [mask_ne (v z hz),mul_zero]

theorem cancel_fibre (h : (preimages F univ y).Finite)
    (q : ∀ x, F x = y → ∀ z, F z = y → Level a p x z → f x = f z)
    (t : ∀ x, F x = y → aggregate e D F b a p x y ≠ 0 → f x = 0) :
    mass e D F (fun x => b x * f x) y = 0 := by
  classical
  let I := preimages F univ y
  let : Fintype I := h.fintype
  let g (x : I) := fun i : {i // p i} => a i.val x.val
  have eq (z x : I) : Level a p z.val x.val ↔ g z = g x :=
    ⟨fun j => funext (fun i => j i.val i.property),fun j i m => congrFun j ⟨i,m⟩⟩
  let w (x : I) := sign (Stratified.signed e D F x.val) • b x.val
  let S := Finset.univ.image g
  have m (x : I) (_ : x ∈ Finset.univ) : g x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [mass,fibreSum,Area.total,tsum_fintype,← smul_mul_assoc]
  rw [← Finset.sum_fiberwise_of_maps_to m]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
  have c : aggregate e D F b a p x.val y = ∑ z : I with g z = g x, w z := by
    simp only [aggregate,mass,fibreSum,Area.total,tsum_fintype,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases v : g z = g x
    · rw [ite_eq_left v,mask_eq ((eq z x).mpr v),mul_one]
    rw [ite_eq_right v,mask_ne (mt (eq z x).mp v),mul_zero,smul_zero]
  have z : aggregate e D F b a p x.val y * f x.val = 0 :=
    (eq_or_ne (aggregate e D F b a p x.val y) 0).elim
      (fun a => by rw [a,zero_mul]) fun a => by rw [t _ x.property.2 a,mul_zero]
  rw [c,Finset.sum_mul] at z
  refine Eq.trans (Finset.sum_congr rfl fun r hr => ?_) z
  rw [q _ r.property.2 _ x.property.2 ((eq r x).mpr (Finset.mem_filter.mp hr).2)]

end QINilpotent.PaperII.Short
