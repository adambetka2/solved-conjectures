module

public import Conway99.SurfaceIdentity
public import Conway99.GridPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V}

local notation "𝔽" => ZMod 2

def liftedCuts (G : _root_.SimpleGraph V) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | ∃ g ∈ edgeChains G,
    (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      g x y + g y z + g x z = f x + f y + f z) ∧
    ∀ x u y v, circuit G x u y v →
      g x u + g u y + g y v + g v x = f x + f u + f y + f v}
  zero_mem' := ⟨0,Submodule.zero_mem _,by simp,by simp⟩
  add_mem' := by
    rintro f f' ⟨g,p,a,b⟩ ⟨g',p',a',b'⟩
    refine ⟨g + g',Submodule.add_mem _ p p',fun x y z i j k => ?_,fun x u y v q => ?_⟩
    · simp only [Matrix.add_apply,Pi.add_apply]
      linear_combination a x y z i j k + a' x y z i j k
    · simp only [Matrix.add_apply,Pi.add_apply]
      linear_combination b x u y v q + b' x u y v q
  smul_mem' := by
    rintro r f ⟨g,p,a,b⟩
    refine ⟨r • g,Submodule.smul_mem _ r p,fun x y z i j k => ?_,fun x u y v q => ?_⟩
    · simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination r * a x y z i j k
    · simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination r * b x u y v q

def fourLift (G : _root_.SimpleGraph V) (w : Matrix V V (ZMod 2)) (x : Matrix V V ℤ) : Prop :=
  (∀ i j, x i j = x j i) ∧ (∀ i j, ¬ G.Adj i j → x i j = 0) ∧ (∀ i j, (x i j : ZMod 2) = w i j) ∧
    (∀ i j k, G.Adj i j → G.Adj j k → G.Adj i k → (4 : ℤ) ∣ x i j + x j k + x i k) ∧
    ∀ i a j b, circuit G i a j b → (4 : ℤ) ∣ x i a + x a j + x j b + x b i

def fourWeights (G : _root_.SimpleGraph V) : Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {w | ∃ x, fourLift G w x}
  zero_mem' := ⟨0,by simp [fourLift]⟩
  add_mem' := by
    rintro w w' ⟨x,a,b,c,d,e⟩ ⟨x',a',b',c',d',e'⟩
    refine ⟨x + x',fun i j => ?_,fun i j n => ?_,fun i j => ?_,fun i j k p q r => ?_,
      fun i s j t q => ?_⟩
    · simp only [Matrix.add_apply,a i j,a' i j]
    · simp only [Matrix.add_apply,b i j n,b' i j n,add_zero]
    · simp only [Matrix.add_apply,Int.cast_add,c i j,c' i j]
    · have t := dvd_add (d i j k p q r) (d' i j k p q r)
      simp only [Matrix.add_apply]
      convert t using 1
      ring
    · have l := dvd_add (e i s j t q) (e' i s j t q)
      simp only [Matrix.add_apply]
      convert l using 1
      ring
  smul_mem' := by
    intro r w m
    have s : r = 0 ∨ r = 1 := by revert r; decide
    rcases s with rfl | rfl
    · rw [zero_smul]
      exact ⟨0,by simp [fourLift]⟩
    · rwa [one_smul]

lemma four_cocycle (h : G.IsSRGWith 99 14 1 2) : fourWeights G ≤ firstCocycles G := by
  rintro w ⟨x,a,b,c,d,e⟩
  have two {n : ℤ} (m : (4 : ℤ) ∣ n) : (n : 𝔽) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr (dvd_trans (by norm_num) m)
  have p : w ∈ edgeChains G := by
    refine ⟨fun i j => ?_,fun i j n => ?_⟩
    · rw [← c i j,← c j i,a i j]
    · rw [← c i j,b i j n,Int.cast_zero]
  have q := perimeter_face h p
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  ext i j
  rw [Matrix.zero_apply]
  by_cases f : G.Adj i j
  · obtain ⟨k,s,t⟩ := Diagonal.triangle h f
    rw [triangle_perimeter h p f s t]
    have l := two (d i j k f t s)
    push_cast at l
    rw [c,c,c] at l
    rw [p.1 k j]
    linear_combination l
  by_cases n : i = j
  · rw [n]; exact q.2.1 j
  obtain ⟨s,t,r⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,f⟩)
  rw [round_perimeter h p r]
  have l := two (e i s j t r)
  push_cast at l
  rw [c,c,c,c] at l
  rw [p.1 i t,p.1 t j]
  linear_combination l

omit [Fintype V] [DecidableEq V] in
lemma four_cut {f : V → 𝔽} (m : cut G f ∈ fourWeights G) : f ∈ liftedCuts G := by
  obtain ⟨x,a,b,c,d,e⟩ := m
  let t (i : V) : ℤ := (f i).val
  have ct (i : V) : (t i : 𝔽) = f i := by
    change (((f i).val : ℤ) : 𝔽) = f i
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have half (i j : V) (k : G.Adj i j) : ∃ n : ℤ, x i j = t i + t j - 2 * n := by
    have l : ((x i j - (t i + t j) : ℤ) : 𝔽) = 0 := by
      push_cast
      rw [c i j,ct,ct]
      change (if G.Adj i j then f i + f j else 0) - (f i + f j) = 0
      rw [ite_eq_left k,sub_self]
    obtain ⟨n,o⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp l
    refine ⟨-n,?_⟩
    push_cast at o
    linarith
  let y (i j : V) : ℤ := if G.Adj i j then (t i + t j - x i j) / 2 else 0
  have val {i j : V} (k : G.Adj i j) : x i j = t i + t j - 2 * y i j := by
    obtain ⟨n,o⟩ := half i j k
    have s : y i j = n := by
      change (if G.Adj i j then (t i + t j - x i j) / 2 else 0) = n
      rw [ite_eq_left k,o]
      omega
    rw [s,o]
  have ys (i j : V) : y i j = y j i := by
    change (if G.Adj i j then (t i + t j - x i j) / 2 else 0) =
      if G.Adj j i then (t j + t i - x j i) / 2 else 0
    simp only [G.adj_comm i j,a i j,add_comm (t i)]
  have two {m n : ℤ} (k : (4 : ℤ) ∣ 2 * m - 2 * n) : (n : 𝔽) = (m : 𝔽) := by
    have s : ((m - n : ℤ) : 𝔽) = 0 := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ?_
      push_cast
      omega
    push_cast at s
    exact (sub_eq_zero.mp s).symm
  refine ⟨Matrix.of fun i j => (y i j : 𝔽),⟨fun i j => ?_,fun i j k => ?_⟩,
    fun i j k p q r => ?_,fun i s j l q => ?_⟩
  · change (y i j : 𝔽) = y j i
    rw [ys]
  · change ((if G.Adj i j then (t i + t j - x i j) / 2 else 0 : ℤ) : 𝔽) = 0
    rw [ite_eq_right k,Int.cast_zero]
  · have o := d i j k p q r
    rw [val p,val q,val r] at o
    have w := two (m := t i + t j + t k) (n := y i j + y j k + y i k) (by convert o using 1; ring)
    push_cast at w
    rw [ct,ct,ct] at w
    exact w
  · have o := e i s j l q
    rw [val q.2.2.1,val q.2.2.2.1,val q.2.2.2.2.1,val q.2.2.2.2.2] at o
    have w := two (m := t i + t s + t j + t l) (n := y i s + y s j + y j l + y l i)
      (by convert o using 1; ring)
    push_cast at w
    rw [ct,ct,ct,ct] at w
    exact w

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma one_lifted : (fun _ : V => (1 : 𝔽)) ∈ liftedCuts G := by
  classical
  have e {i j : V} (k : G.Adj i j) :
      (Matrix.of fun i j => if G.Adj i j then (1 : 𝔽) else 0) i j = 1 := ite_eq_left k
  refine ⟨Matrix.of fun i j => if G.Adj i j then 1 else 0,⟨fun i j => ?_,fun i j k => ?_⟩,
    fun i j k p q r => ?_,fun i s j l q => ?_⟩
  · simp only [Matrix.of_apply,G.adj_comm i j]
  · exact ite_eq_right k
  · rw [e p,e q,e r]
  · rw [e q.2.2.1,e q.2.2.2.1,e q.2.2.2.2.1,e q.2.2.2.2.2]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma lifted_prism {f : V → 𝔽} (m : f ∈ liftedCuts G) {a b c a' b' c' : V}
    (p : circuit G a b b' a') (q : circuit G b c c' b') (r : circuit G c a a' c') :
    f a + f b + f c + f a' + f b' + f c' = 0 := by
  obtain ⟨g,s,t,w⟩ := m
  have e := t a b c p.2.2.1 q.2.2.1 r.2.2.1.symm
  have e' := t a' b' c' p.2.2.2.2.1.symm q.2.2.2.2.1.symm r.2.2.2.2.1
  have i := w _ _ _ _ p
  have j := w _ _ _ _ q
  have k := w _ _ _ _ r
  rw [s.1 b' a',s.1 a' a] at i
  rw [s.1 c' b',s.1 b' b] at j
  rw [s.1 c a,s.1 c' c] at k
  linear_combination two_same (g a b) + two_same (g b c) + two_same (g a c) +
    two_same (g a' b') + two_same (g b' c') + two_same (g a' c') + two_same (g a a') +
    two_same (g b b') + two_same (g c c') - two_same (f a) - two_same (f b) - two_same (f c) -
    two_same (f a') - two_same (f b') - two_same (f c') - e - e' - i - j - k

theorem lifted_even (h : G.IsSRGWith 99 14 1 2) {f : V → 𝔽} (m : f ∈ liftedCuts G) (x : V) :
    ∑ y ∈ G.neighborFinset x, f y = 0 := by
  obtain ⟨g,p,t,w⟩ := m
  let B := G.adjMatrix 𝔽
  let r (i : V) : 𝔽 := ∑ y ∈ G.neighborFinset i, f y
  let N : Matrix V V 𝔽 := Matrix.of fun i j => f i + f j
  have face := perimeter_face h p
  have mid (i j : V) : (B * (Matrix.diagonal f * B)) i j = ∑ k ∈ Diagonal.common G i j, f k := by
    rw [_root_.SimpleGraph.adjMatrix_mul_apply]
    simp only [Matrix.diagonal_mul]
    symm
    have a : ∑ k ∈ Diagonal.common G i j, f k = ∑ k ∈ Diagonal.common G i j, f k * B k j := by
      refine sum_congr rfl fun k n => ?_
      change f k = f k * (if G.Adj k j then 1 else 0)
      rw [ite_eq_left (Diagonal.mem_common.mp n).2.symm,mul_one]
    rw [a]
    refine sum_subset inter_subset_left fun k n o => ?_
    change f k * (if G.Adj k j then 1 else 0) = 0
    rw [ite_eq_right fun e => o (Diagonal.mem_common.mpr ⟨by simpa using n,e.symm⟩),mul_zero]
  have form : perimeter G g = B * (Matrix.diagonal f * B) + N + Matrix.diagonal r := by
    ext i j
    rw [Matrix.add_apply,Matrix.add_apply,mid]
    change _ = _ + (f i + f j) + _
    by_cases n : i = j
    · subst n
      have c : Diagonal.common G i i = G.neighborFinset i := inter_self _
      rw [face.2.1,c,Matrix.diagonal_apply_eq]
      linear_combination -two_same (f i) - two_same (r i)
    rw [Matrix.diagonal_apply_ne _ n]
    by_cases e : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      rw [triangle_perimeter h p e a b,triangle_common_set h e a b,sum_singleton,p.1 k j]
      linear_combination t i j k e b a
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨n,e⟩)
    rw [round_perimeter h p q,q.parents h,sum_pair q.2.1,p.1 i v,p.1 v j]
    linear_combination w i u j v q
  have zero := perimeter_closed h g
  have same {i j : V} (n : i ≠ j) (e : ¬ G.Adj i j) : r i = r j := by
    have z := congrFun (congrFun zero i) j
    rw [form,map_add,map_add,Matrix.add_apply,Matrix.add_apply,Matrix.zero_apply] at z
    have one : bracket G (B * (Matrix.diagonal f * B)) i j = 0 := by
      have s : bracket G (B * (Matrix.diagonal f * B)) = 0 := by
        change B * (B * (Matrix.diagonal f * B)) + B * (Matrix.diagonal f * B) * B = 0
        have k : B * B = B := binaryAdj_sq h
        rw [← Matrix.mul_assoc B B,k,Matrix.mul_assoc B,Matrix.mul_assoc _ B B,k,matrix_same]
      rw [s,Matrix.zero_apply]
    have two : bracket G N i j = r i + r j := by
      rw [bracket_value]
      change (∑ k ∈ G.neighborFinset i, (f k + f j)) + ∑ k ∈ G.neighborFinset j, (f i + f k) = _
      rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq,h.regular.degree_eq]
      have o : (14 : ℕ) • f j = 0 := by rw [nsmul_eq_mul]; exact mul_eq_zero_of_left (by decide) _
      have o' : (14 : ℕ) • f i = 0 := by rw [nsmul_eq_mul]; exact mul_eq_zero_of_left (by decide) _
      rw [o,o',add_zero,zero_add]
    have three : bracket G (Matrix.diagonal r) i j = 0 := by
      rw [bracket_value]
      have a : ∑ k ∈ G.neighborFinset i, Matrix.diagonal r k j = 0 := sum_eq_zero fun k n => by
        refine Matrix.diagonal_apply_ne _ fun s => e ?_
        rw [← s]; simpa using n
      have b : ∑ k ∈ G.neighborFinset j, Matrix.diagonal r i k = 0 := sum_eq_zero fun k n => by
        refine Matrix.diagonal_apply_ne _ fun s => e ?_
        rw [s]; exact (by simpa using n : G.Adj j k).symm
      rw [a,b,add_zero]
    rw [one,two,three,zero_add,add_zero] at z
    exact CharTwo.add_eq_zero.mp z
  have all (i : V) : r i = r x := by
    by_cases n : i = x
    · rw [n]
    by_cases e : G.Adj i x
    · have k : ∃ k, k ∉ insert i (G.neighborFinset i) ∪ insert x (G.neighborFinset x) := by
        by_contra! o
        have c := (card_le_card fun k _ => o k :
          (univ : Finset V).card ≤ (insert i (G.neighborFinset i) ∪
            insert x (G.neighborFinset x)).card)
        have u := card_union_le (insert i (G.neighborFinset i)) (insert x (G.neighborFinset x))
        have a := card_insert_le i (G.neighborFinset i)
        have b := card_insert_le x (G.neighborFinset x)
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq] at a b
        rw [card_univ,h.card] at c
        omega
      obtain ⟨k,o⟩ := k
      simp only [mem_union,mem_insert,_root_.SimpleGraph.mem_neighborFinset,not_or] at o
      exact (same (Ne.symm o.1.1) o.1.2).trans (same (Ne.symm o.2.1) o.2.2).symm
    · exact same n e
  have value (v : V → 𝔽) (i : V) : (B.mulVec v) i = ∑ y ∈ G.neighborFinset i, v y :=
    _root_.SimpleGraph.adjMatrix_mulVec_apply _ _ _
  have fr : B.mulVec f = r := funext fun i => value f i
  have rr : B.mulVec r = r := by
    rw [← fr,Matrix.mulVec_mulVec,show B * B = B from binaryAdj_sq h]
  have z := congrFun rr x
  rw [value,sum_congr rfl fun i _ => all i,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq,nsmul_eq_mul] at z
  have o : ((14 : ℕ) : 𝔽) = 0 := by decide
  rw [o,zero_mul] at z
  exact z.symm

lemma four_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (fourWeights G) + 1 ≤ finrank 𝔽 (liftedCuts G) + finrank 𝔽 (firstClasses G) := by
  let C := LinearMap.range (cut G)
  have a := quotient_dimension (cuts_first h)
  have b : fourWeights G ⊓ C ≤ (liftedCuts G).map (cut G) := by
    rintro _ ⟨m,f,rfl⟩
    exact ⟨f,four_cut m,rfl⟩
  have c := image_dimension (liftedCuts G) (cut G)
  have n : (fun _ : V => (1 : 𝔽)) ≠ 0 := by
    have p : 0 < Fintype.card V := by rw [h.card]; norm_num
    obtain ⟨o⟩ := Fintype.card_pos_iff.mp p
    exact fun e => one_ne_zero (congrFun e o)
  have k : liftedCuts G ⊓ LinearMap.ker (cut G) = Submodule.span 𝔽 {fun _ : V => (1 : 𝔽)} := by
    rw [cut_kernel h]
    exact inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr one_lifted)
  rw [k,finrank_span_singleton n] at c
  have d := Submodule.finrank_sup_add_finrank_inf_eq (fourWeights G) C
  have s : finrank 𝔽 ↥(fourWeights G ⊔ C) ≤ finrank 𝔽 (firstCocycles G) :=
    Submodule.finrank_mono (sup_le (four_cocycle h) (cuts_first h))
  have t := Submodule.finrank_mono b
  change finrank 𝔽 (firstClasses G) + finrank 𝔽 C = _ at a
  omega

theorem kernel_lift (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (edgeKernel G) + 1 ≤
      finrank (ZMod 2) (liftedCuts G) + finrank (ZMod 2) (firstClasses G) := by
  let q (K : Type) [Field K] : Matrix V V K ≃ₗ[K] (V × V → K) :=
    { toFun := fun X i => X i.1 i.2
      invFun := fun f => Matrix.of fun i j => f (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have r : finrank ℚ (edgeKernel G) ≤ finrank 𝔽 (fourWeights G) := by
    rw [← LinearEquiv.finrank_map_eq (q ℚ) (edgeKernel G),
      ← LinearEquiv.finrank_map_eq (q (ZMod 2)) (fourWeights G)]
    refine reduction_dimension 2 _ _ fun x m => ?_
    obtain ⟨X,p,eq⟩ := m
    have c (i j : V) : X i j = (x (i,j) : ℚ) := congrFun eq (i,j)
    have s (i j : V) : x (i,j) = x (j,i) := by
      have k := p.1.1.apply j i
      rw [c,c] at k
      exact_mod_cast k
    refine ⟨Matrix.of fun i j => (x (i,j) : 𝔽),⟨Matrix.of fun i j => x (i,j),s,
      fun i j n => ?_,fun _ _ => rfl,fun i j k a b d => ?_,fun i a j b d => ?_⟩,rfl⟩
    · change x (i,j) = 0
      have k : X i j = 0 := by
        by_cases e : i = j
        · rw [e]; exact (edge_diagonal h p j).1
        · exact p.1.2 e n
      rw [c] at k
      exact_mod_cast k
    · change (4 : ℤ) ∣ x (i,j) + x (j,k) + x (i,k)
      have t := edge_triangle h p a d b
      rw [c,c,c] at t
      have t' : x (i,j) + x (j,k) + x (k,i) = 0 := by exact_mod_cast t
      rw [s i k,t']
      exact dvd_zero _
    · change (4 : ℤ) ∣ x (i,a) + x (a,j) + x (j,b) + x (b,i)
      have t := shift_square h p.1 d
      have z : shift G X = 0 := p.2
      rw [z,Matrix.zero_apply,c,c,c,c] at t
      have t' : x (i,a) + x (a,j) + x (j,b) + x (b,i) = 0 := by exact_mod_cast t.symm
      rw [t']
      exact dvd_zero _
  have d := four_dimension h
  omega

theorem period_surfaces (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (periodSpace G) + 46 ≤
      finrank (ZMod 2) (secondClasses G) + finrank (ZMod 2) (liftedCuts G) := by
  have a := period_rank h
  have b := parity_dimension G
  have c := surface_identity h
  have d := kernel_lift h
  omega

theorem lifted_square_lower (h : G.IsSRGWith 99 14 1 2)
    (l : finrank (ZMod 2) (liftedCuts G) + finrank (ZMod 2) (firstClasses G) ≤ 1) :
    finrank ℚ (squareSpace G) = 298 + finrank ℚ (periodSpace G) ∧
      297 + (Diagonal.grids G).card ≤ finrank ℚ (squareSpace G) := by
  have a := period_rank h
  have b := kernel_lift h
  have c := grid_period h
  omega

theorem bounds_meet (h : G.IsSRGWith 99 14 1 2)
    (l : finrank (ZMod 2) (liftedCuts G) + finrank (ZMod 2) (firstClasses G) ≤ 1)
    (s : finrank (ZMod 2) (secondClasses G) ≤ 45) :
    finrank ℚ (squareSpace G) = 298 := by
  have a := lifted_square_lower h l
  have b := period_surfaces h
  omega

end Conway99.Correspondence
