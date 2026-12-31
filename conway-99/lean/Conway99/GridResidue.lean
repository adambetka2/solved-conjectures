module

public import Conway99.GridThreshold

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest

lemma symmetric_even {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ι → ℤ)
    (s : ∀ i j, n i j = n j i) (z : ∀ i, n i i = 0) : ((∑ i, ∑ j, n i j : ℤ) : ZMod 2) = 0 := by
  push_cast
  rw [← Fintype.sum_prod_type']
  refine sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ a e => ?_)
    (fun _ _ => mem_univ _) fun p _ => p.swap_swap
  · change (n p.1 p.2 : ZMod 2) + (n p.2 p.1 : ZMod 2) = 0
    rw [s p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · have k : p.2 = p.1 := congrArg Prod.fst e
    apply a
    rw [k,z,Int.cast_zero]

lemma residue_finish : ∀ A r δ h : ZMod 4,
    99 * A + 44 * r + 22 * δ = (2 * h + 1) * (9 * (A + h) - 45) → h = 1 + 2 * δ := by
  decide

theorem residue_rule {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ι → ℤ)
    (s : ∀ i j, n i j = n j i) (z : ∀ i, n i i = 0) (v : ι → ℤ)
    (e : ∀ i, 11 * (9 * v i + 2 * ∑ j, n i j * v j) = 9 * ∑ j, v j) (o : ∃ i, Odd (v i)) :
    (8 : ℤ) ∣ (Fintype.card ι : ℤ) - 3 - 2 * ∑ i, ∑ j, n i j := by
  obtain ⟨i₀,o⟩ := o
  set C := ∑ j, v j with c
  have co : Odd C := by
    have t := e i₀
    rw [Int.odd_iff] at o ⊢
    omega
  have vo (i : ι) : Odd (v i) := by
    have t := e i
    rw [Int.odd_iff] at co ⊢
    omega
  choose a ha using vo
  obtain ⟨b,hb⟩ := co
  let d (i : ι) := ∑ j, n i j
  let q (i : ι) := ∑ j, n i j * a j
  have f (i : ι) : 99 * a i + 22 * q i + 11 * d i = 9 * b - 45 := by
    have t := e i
    have u : ∑ j, n i j * v j = 2 * q i + d i := by
      change _ = 2 * ∑ j, n i j * a j + ∑ j, n i j
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [ha j]; ring
    rw [u,ha i,hb] at t
    linarith
  let A := ∑ i, a i
  let R := ∑ i, d i * a i
  let D := ∑ i, d i
  have r : ∑ i, q i = R := by
    change (∑ i, ∑ j, n i j * a j) = ∑ j, (∑ i, n j i) * a j
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [s i j]
  have t : 99 * A + 22 * R + 11 * D = (Fintype.card ι : ℤ) * (9 * b - 45) := by
    rw [← r]
    change 99 * (∑ i, a i) + 22 * (∑ i, q i) + 11 * (∑ i, d i) = _
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,sum_congr rfl fun i _ => f i,
      sum_const,card_univ,nsmul_eq_mul]
  have g : 2 * A + (Fintype.card ι : ℤ) = 2 * b + 1 := by
    rw [← hb,c]
    change 2 * (∑ i, a i) + _ = _
    rw [mul_sum,sum_congr rfl fun j (_ : j ∈ univ) => ha j,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,mul_one]
  have dz : ((D : ℤ) : ZMod 2) = 0 := symmetric_even n s z
  have rz : ((R : ℤ) : ZMod 2) = 0 := by
    have m (i : ι) : (a i : ZMod 2) = (b : ZMod 2) + 1 + (d i : ZMod 2) := by
      have w := congrArg (Int.cast : ℤ → ZMod 2) (f i)
      push_cast at w
      have x : ∀ a q d b : ZMod 2, 99 * a + 22 * q + 11 * d = 9 * b - 45 → a = b + 1 + d := by
        decide
      exact x _ _ _ _ w
    have y : ∀ d b : ZMod 2, d * (b + 1 + d) = d * b := by decide
    change ((∑ i, d i * a i : ℤ) : ZMod 2) = 0
    push_cast
    rw [sum_congr rfl fun i _ => by rw [m i,y],← sum_mul]
    have dz' : (∑ i, (d i : ZMod 2)) = 0 := by
      rw [← Int.cast_sum]
      exact dz
    rw [dz',zero_mul]
  obtain ⟨ρ,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd R 2).mp rz
  obtain ⟨δ,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd D 2).mp dz
  push_cast at hr hd
  have hg : (Fintype.card ι : ℤ) = 2 * (b - A) + 1 := by linarith
  have w := congrArg (Int.cast : ℤ → ZMod 4) t
  rw [hr,hd,hg] at w
  push_cast at w
  have x := residue_finish (A : ZMod 4) (ρ : ZMod 4) (δ : ZMod 4) ((b : ZMod 4) - A) (by
    rw [show (A : ZMod 4) + ((b : ZMod 4) - A) = b by ring]
    linear_combination w)
  have k : (((b - A - 1 - 2 * δ : ℤ)) : ZMod 4) = 0 := by
    push_cast
    rw [x]
    ring
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp k
  push_cast at hu
  change (8 : ℤ) ∣ (Fintype.card ι : ℤ) - 3 - 2 * D
  exact ⟨u,by rw [hg,hd]; linarith⟩

lemma primitive_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (c : ι → ℚ)
    (n : c ≠ 0) (e : (M.map (Int.cast : ℤ → ℚ)) *ᵥ c = 0) :
    ∃ v : ι → ℤ, M *ᵥ v = 0 ∧ ∃ i, Odd (v i) := by
  have d : M.det = 0 := by
    have t := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c,n,e⟩
    have u := RingHom.map_det (Int.castRingHom ℚ) M
    rw [RingHom.mapMatrix_apply] at u
    change ((M.det : ℤ) : ℚ) = (M.map (Int.cast : ℤ → ℚ)).det at u
    rw [t] at u
    exact_mod_cast u
  obtain ⟨w,wn,we⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  obtain ⟨i,hi⟩ := Function.ne_iff.mp wn
  obtain ⟨v,hv,g⟩ := univ.extract_gcd w ⟨i,mem_univ i⟩
  have q : univ.gcd w ≠ 0 := fun a => hi (Finset.gcd_eq_zero_iff.mp a i (mem_univ i))
  refine ⟨v,?_,?_⟩
  · funext j
    have t := congrFun we j
    have s : (M *ᵥ w) j = univ.gcd w * (M *ᵥ v) j := by
      simp only [Matrix.mulVec,dotProduct,mul_sum]
      exact sum_congr rfl fun k _ => by rw [hv k (mem_univ k)]; ring
    rw [s] at t
    exact (mul_eq_zero.mp t).resolve_left q
  · by_contra! a
    have b : (2 : ℤ) ∣ univ.gcd v := Finset.dvd_gcd fun j _ => (a j).two_dvd
    rw [g] at b
    norm_num at b

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}

lemma overlap_choose (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ Diagonal.grids G)
    (gt : T ∈ Diagonal.grids G) (n : S ≠ T) :
    (S ∩ T).card.choose 2 = if 1 < (S ∩ T).card then 3 else 0 := by
  split_ifs with c
  · obtain ⟨i,mi,j,mj,ij⟩ := one_lt_card.mp c
    have adj {x y : V} (mx : x ∈ S ∩ T) (my : y ∈ S ∩ T) (xy : x ≠ y) : G.Adj x y := by
      by_contra a
      exact n (grid_unique h gs gt (mem_inter.mp mx).1 (mem_inter.mp my).1 (mem_inter.mp mx).2
        (mem_inter.mp my).2 (Diagonal.mem_across.mpr ⟨xy,a⟩))
    have e := adj mi mj ij
    obtain ⟨t,a,b⟩ := Diagonal.triangle h e
    have close {U : Finset V} (gu : U ∈ Diagonal.grids G) (mi : i ∈ U) (mj : j ∈ U) : t ∈ U := by
      have w := grid_third h gu e a b
      by_contra k
      simp [marker,mi,mj,k] at w
    have f : S ∩ T = {i,j,t} := by
      ext k
      rw [mem_insert,mem_insert,mem_singleton]
      constructor
      · intro mk
        by_contra! u
        have w : k ∈ Diagonal.common G i j :=
          Diagonal.mem_common.mpr ⟨adj mi mk u.1.symm,adj mj mk u.2.1.symm⟩
        rw [triangle_common h e a b,mem_singleton] at w
        exact u.2.2 w
      · rintro (rfl | rfl | rfl)
        · exact mi
        · exact mj
        · exact mem_inter.mpr ⟨close gs (mem_inter.mp mi).1 (mem_inter.mp mj).1,
            close gt (mem_inter.mp mi).2 (mem_inter.mp mj).2⟩
    rw [f,card_eq_three.mpr ⟨i,j,t,ij,a.ne,b.ne,rfl⟩]
    rfl
  · interval_cases (S ∩ T).card <;> rfl

def lineSharing (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Diagonal.grids G).offDiag.filter fun p => 1 < (p.1 ∩ p.2).card).card

lemma line_sharing_even (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : 2 ∣ lineSharing G := by
  have a : ((lineSharing G : ℕ) : ZMod 2) = 0 := by
    rw [lineSharing,card_eq_sum_ones,Nat.cast_sum]
    refine sum_involution (fun p _ => p.swap) (fun _ _ => ?_) (fun p m _ e => ?_)
      (fun p m => ?_) fun p _ => p.swap_swap
    · rw [Nat.cast_one]
      exact CharTwo.add_self_eq_zero _
    · exact (mem_offDiag.mp (mem_filter.mp m).1).2.2 (congrArg Prod.snd e)
    · have t := mem_offDiag.mp (mem_filter.mp m).1
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨t.2.1,t.1,t.2.2.symm⟩,?_⟩
      rw [Prod.fst_swap,Prod.snd_swap,inter_comm]
      exact (mem_filter.mp m).2
  exact (ZMod.natCast_eq_zero_iff _ 2).mp a

lemma grid_kernel (h : G.IsSRGWith 99 14 1 2) (c : Diagonal.grids G → ℚ)
    (m : gridCombination G c ∈ tests G) (T : Diagonal.grids G) :
    11 * ∑ S, ((overlaps G T S : ℤ) : ℚ) * c S = 9 * ∑ S, c S := by
  have t := witness_tests h T.property m
  simp only [gridCombination,Fintype.linearCombination_apply,Matrix.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,witness_overlap h T,smul_eq_mul] at t
  have s : ∑ S, c S * (2268 - 2772 * ((overlaps G T S : ℤ) : ℚ)) =
      2268 * ∑ S, c S - 2772 * ∑ S, ((overlaps G T S : ℤ) : ℚ) * c S := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by ring
  rw [s] at t
  linarith

theorem grid_dependence (h : G.IsSRGWith 99 14 1 2)
    (p : finrank ℚ (periodSpace G) < (Diagonal.grids G).card) :
    ∃ c : Diagonal.grids G → ℚ, c ≠ 0 ∧ gridCombination G c ∈ tests G := by
  by_contra! a
  have i : LinearMap.ker (gridCombination G) = ⊥ := by
    refine eq_bot_iff.mpr fun c z => (Submodule.mem_bot ℚ).mpr ?_
    by_contra n
    exact a c n (by rw [show gridCombination G c = 0 from z]; exact Submodule.zero_mem _)
  have j : tests G ⊓ LinearMap.range (gridCombination G) = ⊥ := by
    refine eq_bot_iff.mpr fun X q => (Submodule.mem_bot ℚ).mpr ?_
    obtain ⟨c,rfl⟩ := q.2
    by_cases n : c = 0
    · rw [n,map_zero]
    · exact absurd q.1 (a c n)
  have l : tests G ⊔ LinearMap.range (gridCombination G) ≤ gridTests G := by
    refine sup_le_sup_left ?_ _
    rintro _ ⟨c,rfl⟩
    rw [gridCombination,Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨S.val,S.property,rfl⟩)
  have x := Submodule.finrank_mono l
  have y := Submodule.finrank_sup_add_finrank_inf_eq (tests G) (LinearMap.range (gridCombination G))
  have k := (gridCombination G).finrank_range_add_finrank_ker
  rw [j,finrank_bot] at y
  rw [i,finrank_bot,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at k
  have e := grid_excess h
  have r := period_rank h
  omega

theorem grid_residue (h : G.IsSRGWith 99 14 1 2)
    (p : finrank ℚ (periodSpace G) < (Diagonal.grids G).card) :
    (Diagonal.grids G).card % 8 = (3 + 2 * lineSharing G) % 8 := by
  obtain ⟨c,cn,m⟩ := grid_dependence h p
  let O := overlaps G
  let M : Matrix (Diagonal.grids G) (Diagonal.grids G) ℤ := Matrix.of fun T S => 11 * O T S - 9
  have k : (M.map (Int.cast : ℤ → ℚ)) *ᵥ c = 0 := by
    funext T
    have t := grid_kernel h c m T
    change ∑ S, ((11 * O T S - 9 : ℤ) : ℚ) * c S = 0
    push_cast
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    linarith
  obtain ⟨v,vk,vo⟩ := primitive_kernel M c cn k
  let n (T S : Diagonal.grids G) : ℤ :=
    if T = S then 0 else if 1 < (T.val ∩ S.val).card then 3 else 0
  have w (T S : Diagonal.grids G) : O T S = (if T = S then 9 else 0) + 2 * n T S := by
    change overlaps G T S = _
    by_cases a : T = S
    · simp only [overlaps,Matrix.of_apply,n,ite_eq_left a,ite_eq_left a.symm,mul_zero,add_zero]
    · have b : S.val ≠ T.val := fun e => a (Subtype.ext e.symm)
      simp only [overlaps,Matrix.of_apply,n,ite_eq_right a,ite_eq_right (Ne.symm a),zero_add]
      rw [overlap_choose h S.property T.property b,inter_comm]
      split_ifs <;> rfl
  have r := residue_rule n
    (fun T S => by simp only [n,eq_comm (a := T),inter_comm T.val]) (fun T => ite_eq_left rfl) v
    (fun T => by
      have t := congrFun vk T
      change ∑ S, (11 * O T S - 9) * v S = 0 at t
      have u : ∑ S, (11 * O T S - 9) * v S =
          11 * (9 * v T + 2 * ∑ S, n T S * v S) - 9 * ∑ S, v S := by
        have x (S : Diagonal.grids G) : (11 * O T S - 9) * v S =
            99 * (if T = S then v S else 0) + 22 * (n T S * v S) - 9 * v S := by
          rw [w T S]
          split_ifs <;> ring
        rw [sum_congr rfl fun S _ => x S,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
          ← mul_sum,sum_ite_eq,ite_eq_left (mem_univ T)]
        ring
      rw [u] at t
      linarith) vo
  have q : ∑ T, ∑ S, n T S = 3 * (lineSharing G : ℤ) := by
    have a : ∑ T, ∑ S, n T S = ∑ p ∈ Diagonal.grids G ×ˢ Diagonal.grids G,
        if p.1 ≠ p.2 ∧ 1 < (p.1 ∩ p.2).card then (3 : ℤ) else 0 := by
      rw [sum_product,← sum_coe_sort (Diagonal.grids G)]
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_coe_sort (Diagonal.grids G)]
      refine sum_congr rfl fun S _ => ?_
      by_cases b : T = S
      · simp [n,b]
      · have c : T.val ≠ S.val := fun e => b (Subtype.ext e)
        simp [n,b,c]
    have b : (Diagonal.grids G ×ˢ Diagonal.grids G).filter
        (fun p => p.1 ≠ p.2 ∧ 1 < (p.1 ∩ p.2).card) =
        (Diagonal.grids G).offDiag.filter fun p => 1 < (p.1 ∩ p.2).card := by
      ext p
      simp only [mem_filter,mem_product,mem_offDiag]
      tauto
    rw [a,← sum_filter,b,sum_const,nsmul_eq_mul,lineSharing]
    ring
  have ev := line_sharing_even G
  rw [q] at r
  rw [Fintype.card_coe] at r
  omega

theorem grid_full (h : G.IsSRGWith 99 14 1 2) (r : (Diagonal.grids G).card % 4 ≠ 3) :
    (Diagonal.grids G).card ≤ finrank ℚ (periodSpace G) := by
  by_contra! p
  have a := grid_residue h p
  have b := line_sharing_even G
  omega

theorem grid_gain (h : G.IsSRGWith 99 14 1 2) (r : (Diagonal.grids G).card % 4 ≠ 3) :
    289 + (Diagonal.grids G).card ≤ finrank ℚ (squareSpace G) := by
  have a := grid_full h r
  have b := period_rank h
  have c := edge_nine h
  omega

theorem grid_any (h : G.IsSRGWith 99 14 1 2) (n : (Diagonal.grids G).Nonempty) :
    290 ≤ finrank ℚ (squareSpace G) := by
  have a := threshold_lower h
  have b := card_pos.mpr n
  by_cases r : (Diagonal.grids G).card % 4 = 3
  · omega
  · have c := grid_gain h r
    omega

theorem grid_thirty_one (h : G.IsSRGWith 99 14 1 2) (g : (Diagonal.grids G).card = 31)
    (e : lineSharing G % 4 = 0) : 320 ≤ finrank ℚ (squareSpace G) := by
  by_contra! m
  have b := period_rank h
  have c := edge_nine h
  have a := grid_residue h (by omega)
  omega

theorem grid_exact (h : G.IsSRGWith 99 14 1 2) (r : (Diagonal.grids G).card % 4 ≠ 3)
    (p : finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) = 298 + (Diagonal.grids G).card := by
  have a := grid_full h r
  have b := period_rank h
  omega

theorem grid_required (h : G.IsSRGWith 99 14 1 2)
    (p : finrank ℚ (periodSpace G) ≤ (Diagonal.grids G).card)
    (m : 320 ≤ finrank ℚ (squareSpace G)) :
    22 + finrank ℚ (edgeKernel G) ≤ (Diagonal.grids G).card := by
  have b := period_rank h
  omega

theorem grid_remaining (h : G.IsSRGWith 99 14 1 2) :
    320 ≤ finrank ℚ (squareSpace G) ∨ (Diagonal.grids G).card ≤ 30 ∨
      (Diagonal.grids G).card = 31 ∧ lineSharing G % 4 = 2 := by
  by_contra! a
  obtain ⟨m,g,p⟩ := a
  have l := threshold_lower h
  have e : (Diagonal.grids G).card = 31 := by omega
  have b := period_rank h
  have c := edge_nine h
  have r := grid_residue h (by omega)
  have q := p e
  omega

end Conway99.Correspondence
