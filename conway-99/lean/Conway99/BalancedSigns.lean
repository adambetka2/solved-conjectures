module

public import Conway99.BalancedSupport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v t : V} {f : V → ℚ} {r c : ℚ}

open Rigidity

lemma additive_constant (h : G.IsSRGWith 99 14 1 2)
    (p : ∀ ⦃i a j b⦄, circuit G i a j b → f i + f j = f a + f b) (x y : V) :
    f x = f y := by
  have t : signProjection G (endpoints V f) = 0 := by
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,l⟩ := circuit_of_across h m
      rw [sign_circuit h _ l,Matrix.zero_apply]
      change (f i + f j + (f j + f i) - (f a + f b + (f b + f a))) / 4 = 0
      linarith [p l]
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  have z : f ∈ LinearMap.ker ((contact G).comp (potential G)) := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,potential_apply,t,smul_zero,map_zero]
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (contact_potential_kernel h z)
  rfl

theorem absolute_constant (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (n : ∀ i, f i ≠ 0) (x y : V) : f x = f y ∨ f x = -f y := by
  have a (i : V) : (f i : ℝ) ≠ 0 := by exact_mod_cast n i
  have e : Real.log (f x) - Real.log (f y) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro w
    rw [map_sub,sub_eq_zero]
    apply additive_constant (f := fun i => w (Real.log (f i))) h _ x y
    intro i u j v l
    rw [← map_add,← map_add,← Real.log_mul (a i) (a j),← Real.log_mul (a u) (a v),
      ← Rat.cast_mul,← Rat.cast_mul,p l]
  have m : |(f x : ℝ)| = |(f y : ℝ)| := by
    apply Real.log_injOn_pos (abs_pos.mpr (a x)) (abs_pos.mpr (a y))
    rw [Real.log_abs,Real.log_abs,sub_eq_zero.mp e]
  exact_mod_cast abs_eq_abs.mp m

lemma affine_exterior (q : affineLaw G f r c) (e : G.Adj x y) (a : G.Adj x z)
    (b : G.Adj y z) : ∑ u ∈ exterior G x y z, f u = r * f x + c - f y - f z := by
  have i : y ∈ G.neighborFinset x := by simpa using e
  have j : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm,by simpa using a⟩
  rw [← q x,← sum_erase_add _ f i,add_sub_cancel_right,
    ← sum_erase_add _ f j,add_sub_cancel_right]
  rfl

lemma affine_triangle (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (e : G.Adj x y) (a : G.Adj x z)
    (b : G.Adj y z) (m : f x ≠ f y) : f x + f y + f z = c := by
  let d : G.Dart := ⟨(x,y),e⟩
  have v : f x * (∑ u ∈ exterior G y x z, f u) = f y * (∑ u ∈ exterior G x y z, f u) := by
    rw [← parallel_sum_snd (a := d) h a b,← parallel_sum (a := d) h a b,mul_sum,mul_sum]
    refine sum_congr rfl fun j t => p ?_
    exact square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp t)
  rw [affine_exterior q e a b,affine_exterior q e.symm b a] at v
  have u : (f x - f y) * (f x + f y + f z - c) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr m))

lemma varying_edge (h : G.IsSRGWith 99 14 1 2) (n : ¬∃ c : ℚ, ∀ i, f i = c) :
    ∃ x y, G.Adj x y ∧ f x ≠ f y := by
  by_contra! p
  have a : 0 < Fintype.card V := by rw [h.card]; norm_num
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp a
  refine n ⟨f x,fun y => ?_⟩
  by_cases e : y = x
  · rw [e]
  by_cases d : G.Adj y x
  · exact p y x d
  obtain ⟨u,v,k⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨e,d⟩)
  exact (p y u k.2.2.1).trans (p u x k.2.2.2.1)

theorem normalized_signs (h : G.IsSRGWith 99 14 1 2) (p : oppositeProduct G f)
    (q : affineLaw G f r c) (s : ∀ i, f i ≠ 0) (n : ¬∃ c : ℚ, ∀ i, f i = c) :
    ∃ g : V → ℚ, (∀ i, g i = 1 ∨ g i = -1) ∧ oppositeProduct G g ∧ affineLaw G g r 1 := by
  obtain ⟨x,y,e,t⟩ := varying_edge h n
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  have k := affine_triangle h p q e a b t
  have m := (absolute_constant h p s x y).resolve_left t
  have l : f z = c := by linarith
  have w : c ≠ 0 := l ▸ s z
  refine ⟨fun i => f i / c,fun i => ?_,?_,?_⟩
  · change f i / c = 1 ∨ f i / c = -1
    rcases absolute_constant h p s i z with u | u
    · exact Or.inl (by rw [u,l,div_self w])
    exact Or.inr (by rw [u,l,neg_div,div_self w])
  · intro i u j v d
    rw [div_mul_div_comm,div_mul_div_comm,p d]
  intro i
  rw [← sum_div,q i,add_div,div_self w,mul_div_assoc]
def firstSign (f : V → ℚ) : Finset V := univ.filter (fun i => f i = 1)

omit [DecidableEq V] in
lemma positive_iff : x ∈ firstSign f ↔ f x = 1 := by simp [firstSign]

omit [DecidableEq V] in
lemma other_sign (v : ∀ i, f i = 1 ∨ f i = -1) (m : x ∉ firstSign f) : f x = -1 :=
  (v x).resolve_left (mt positive_iff.mpr m)

lemma binary_mark (v : ∀ i, f i = 1 ∨ f i = -1) (x : V) :
    f x = 2 * marker (firstSign f) x - 1 := by
  by_cases a : x ∈ firstSign f
  · rw [marker,ite_eq_left a,positive_iff.mp a]
    norm_num
  rw [marker,ite_eq_right a,other_sign v a]
  norm_num

lemma sign_hit (h : G.IsSRGWith 99 14 1 2) (v : ∀ i, f i = 1 ∨ f i = -1)
    (q : affineLaw G f r 1) (x : V) :
    2 * (hit G (firstSign f) x : ℚ) = r * f x + 15 := by
  have t := q x
  conv_lhs at t => arg 2; ext i; rw [binary_mark v i]
  rw [sum_sub_distrib,← mul_sum,marker_neighbors,sum_const,nsmul_eq_mul,
    G.card_neighborFinset_eq_degree,h.regular x] at t
  push_cast at t
  linarith

lemma sign_positive (h : G.IsSRGWith 99 14 1 2) (v : ∀ i, f i = 1 ∨ f i = -1)
    (q : affineLaw G f r 1) (a : r = 3 ∨ r = -4) : r = 3 := by
  refine a.resolve_right ?_
  intro b
  have g : 0 < Fintype.card V := by rw [h.card]; norm_num
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp g
  have k := sign_hit h v q x
  rw [b] at k
  rcases v x with e | e
  · have t : 2 * hit G (firstSign f) x = 11 := by
      exact_mod_cast (show 2 * (hit G (firstSign f) x : ℚ) = 11 by linarith)
    omega
  have t : 2 * hit G (firstSign f) x = 19 := by
    exact_mod_cast (show 2 * (hit G (firstSign f) x : ℚ) = 19 by linarith)
  omega

lemma sign_partition (h : G.IsSRGWith 99 14 1 2) (v : ∀ i, f i = 1 ∨ f i = -1)
    (q : affineLaw G f 3 1) (x : V) :
    hit G (firstSign f) x = 6 + 3 * mark (firstSign f) x := by
  have k := sign_hit h v q x
  rw [binary_mark v x,marker_cast] at k
  exact_mod_cast (show (hit G (firstSign f) x : ℚ) =
    6 + 3 * (mark (firstSign f) x : ℚ) by linarith)

theorem sign_card (h : G.IsSRGWith 99 14 1 2) (v : ∀ i, f i = 1 ∨ f i = -1)
    (q : affineLaw G f 3 1) : (firstSign f).card = 54 := by
  have t := total h (firstSign f)
  simp_rw [sign_partition h v q] at t
  rw [sum_add_distrib,← mul_sum,mark_sum,sum_const,card_univ,h.card,nsmul_eq_mul] at t
  omega

theorem sign_common (h : G.IsSRGWith 99 14 1 2) (v : ∀ i, f i = 1 ∨ f i = -1)
    (p : oppositeProduct G f) (q : affineLaw G f 3 1) (i : x ∈ firstSign f)
    (j : y ∉ firstSign f) : (firstSign f ∩ Diagonal.common G x y).card = 1 := by
  have a := positive_iff.mp i
  have b := other_sign v j
  have d : f x ≠ f y := by rw [a,b]; norm_num
  by_cases e : G.Adj x y
  · obtain ⟨z,l,m⟩ := Diagonal.triangle h e
    have t := affine_triangle h p q e l m d
    have zf : z ∈ firstSign f := positive_iff.mpr (by linarith)
    rw [triangle_common h e l m]
    simp [zf]
  obtain ⟨u,w,k⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨ne_of_apply_ne f d,e⟩)
  have t := p k
  rw [a,b,one_mul] at t
  rw [k.parents h]
  rcases v u with m | m
  · have so : u ∈ firstSign f := positive_iff.mpr m
    have no : w ∉ firstSign f := by
      intro mw
      rw [m,positive_iff.mp mw] at t
      norm_num at t
    have I : firstSign f ∩ {u,w} = {u} := by
      ext l
      rw [mem_inter,mem_insert,mem_singleton,mem_singleton]
      exact ⟨fun ⟨a,r⟩ => r.resolve_right (fun k => no (k ▸ a)),fun d => ⟨d.symm ▸ so,.inl d⟩⟩
    rw [I,card_singleton]
  have no : u ∉ firstSign f := by rw [positive_iff,m]; norm_num
  have so : w ∈ firstSign f := positive_iff.mpr (by rw [m] at t; linarith)
  have I : firstSign f ∩ {u,w} = {w} := by
    ext l
    rw [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨a,r⟩ => r.resolve_left (fun k => no (k ▸ a)),fun d => ⟨d.symm ▸ so,.inr d⟩⟩
  rw [I,card_singleton]

end Conway99.Correspondence
