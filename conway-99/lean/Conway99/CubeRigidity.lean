module

public import Conway99.CubeClasses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℂ} {x y z u v : V} {α β : ℂ}

lemma triangle_frame (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y)
    (x₀ : V) : ∃ e : Fin 11 × Fin 3 ≃ {x // f x = f x₀}, ∀ a b,
      G.Adj (e a).val (e b).val ↔ a ≠ b ∧ a.1 = b.1 := by
  classical
  let S := {x // f x = f x₀}
  let r : Setoid S :=
    { r := fun a b => a = b ∨ G.Adj a.val b.val
      iseqv := by
        refine ⟨fun _ => .inl rfl,fun q => q.imp Eq.symm fun a => a.symm,?_⟩
        rintro a b c (rfl|i) (rfl|j)
        · exact .inl rfl
        · exact .inr j
        · exact .inr i
        by_cases o : a = c
        · exact .inl o
        right
        have ka := a.property
        have kb := b.property
        have kc := c.property
        rcases alike_mate h p n i.symm (ka.trans kb.symm) j (kc.trans kb.symm) with k|k
        · exact (o (Subtype.ext k.symm)).elim
        rw [k]
        exact (mate_adj h i.symm).2 }
  have size (q : Quotient r) : Fintype.card {s : S // Quotient.mk r s = q} = 3 := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    have t := alike_two h p n a.val
    have k : ({s : S | Quotient.mk r s = Quotient.mk r a} : Finset S).map
        (Function.Embedding.subtype _) = insert a.val (alike G f a.val) := by
      ext w
      simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply,mem_insert,
        mem_alike]
      constructor
      · rintro ⟨s,i,rfl⟩
        have i : s = a ∨ G.Adj s.val a.val := Quotient.exact i
        rcases i with rfl|i
        · exact .inl rfl
        exact .inr ⟨i.symm,s.property.trans a.property.symm⟩
      rintro (rfl|⟨i,j⟩)
      · exact ⟨a,rfl,rfl⟩
      exact ⟨⟨w,j.trans a.property⟩,Quotient.sound (show _ ∨ _ from .inr i.symm),rfl⟩
    have c := congrArg card k
    rw [card_map,card_insert_of_notMem (fun m => (mem_alike.mp m).1.ne rfl),t] at c
    rw [Fintype.card_subtype]
    exact c
  have total : Fintype.card S = 33 := by
    rw [← colored_card h p n x₀,Fintype.card_subtype]
    unfold colored
    congr
  have blocks : Fintype.card (Quotient r) = 11 := by
    have s := Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))
    rw [Fintype.card_sigma] at s
    simp only [size,sum_const,card_univ,smul_eq_mul,total] at s
    omega
  let k : Quotient r ≃ Fin 11 := Fintype.equivFinOfCardEq blocks
  let m (q : Quotient r) : {s : S // Quotient.mk r s = q} ≃ Fin 3 := Fintype.equivFinOfCardEq (size q)
  let e : S ≃ Fin 11 × Fin 3 :=
    (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm.trans
      ((Equiv.sigmaCongrRight m).trans ((Equiv.sigmaEquivProd _ _).trans (k.prodCongr (Equiv.refl _))))
  have first (s : S) : (e s).1 = k (Quotient.mk r s) := rfl
  refine ⟨e.symm,fun a b => ?_⟩
  have fa : a.1 = k (Quotient.mk r (e.symm a)) := by rw [← first,Equiv.apply_symm_apply]
  have fb : b.1 = k (Quotient.mk r (e.symm b)) := by rw [← first,Equiv.apply_symm_apply]
  rw [fa,fb]
  constructor
  · intro i
    refine ⟨?_,congrArg k (Quotient.sound (show _ ∨ _ from .inr i))⟩
    rintro rfl
    exact i.ne rfl
  rintro ⟨i,j⟩
  have o : e.symm a = e.symm b ∨ G.Adj (e.symm a).val (e.symm b).val :=
    Quotient.exact (k.injective j)
  exact o.resolve_left fun o => i (e.symm.injective o)

omit [DecidableEq V] in
theorem cube_labels (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (x y : V) : f x = f y := by
  classical
  by_contra d
  have n : ∃ x y, f x ≠ f y := ⟨x,y,d⟩
  obtain ⟨e,adj⟩ := triangle_frame h p n x
  let S := {z // f z = f y}
  have total : Fintype.card S = 33 := by
    rw [← colored_card h p n y,Fintype.card_subtype]
    unfold colored
    congr
  let k : S ≃ Fin 33 := Fintype.equivFinOfCardEq total
  let l (j : Fin 33) : (Fin 11 → Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun w => ∑ a : Fin 11 × Fin 3, w a.1 a.2 * G.adjMatrix ℚ (e a).val (k.symm j).val
      map_add' := by
        intro v w
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ => add_mul _ _ _
      map_smul' := by
        intro c w
        rw [RingHom.id_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _ }
  apply eleven_blocks l
  intro w
  have count (a b : Fin 11 × Fin 3) : ∑ j, G.adjMatrix ℚ (e a).val (k.symm j).val *
      G.adjMatrix ℚ (e b).val (k.symm j).val =
        1 + (if a = b then 6 else 0) - if a.1 = b.1 then 1 else 0 := by
    have c := common_color h p n (x := (e a).val) (y := (e b).val) (p.cube y)
      (by rw [(e a).property]; exact Ne.symm d) ((e b).property.trans (e a).property.symm)
    have s : ∑ j, G.adjMatrix ℚ (e a).val (k.symm j).val * G.adjMatrix ℚ (e b).val (k.symm j).val =
        ((Diagonal.common G (e a).val (e b).val ∩ colored f (f y)).card : ℚ) := by
      rw [Equiv.sum_comp k.symm fun s : S => G.adjMatrix ℚ (e a).val s.val *
        G.adjMatrix ℚ (e b).val s.val]
      have t := sum_subtype (p := fun z => f z = f y) (F := inferInstanceAs (Fintype S)) (colored f (f y))
        (fun z => mem_colored) fun z => G.adjMatrix ℚ (e a).val z * G.adjMatrix ℚ (e b).val z
      rw [← t]
      have u (z : V) : G.adjMatrix ℚ (e a).val z * G.adjMatrix ℚ (e b).val z =
          if z ∈ Diagonal.common G (e a).val (e b).val then 1 else 0 := by
        simp only [_root_.SimpleGraph.adjMatrix_apply,Diagonal.mem_common,ite_mul,one_mul,zero_mul]
        split_ifs <;> simp_all
      simp only [u,sum_boole]
      rw [filter_mem_eq_inter,inter_comm]
    rw [s,c]
    by_cases i : a = b
    · subst i
      simp
    have o : (e a).val ≠ (e b).val := fun o => i (e.injective (Subtype.ext o))
    rw [ite_eq_right o,ite_eq_right i]
    by_cases g : a.1 = b.1
    · rw [ite_eq_left ((adj a b).mpr ⟨i,g⟩),ite_eq_left g]
      norm_num
    rw [ite_eq_right fun q => g ((adj a b).mp q).2,ite_eq_right g]
    norm_num
  have expand : ∑ j, (l j w)^2 = ∑ a : Fin 11 × Fin 3, ∑ b : Fin 11 × Fin 3,
      w a.1 a.2 * w b.1 b.2 * (1 + (if a = b then 6 else 0) - if a.1 = b.1 then 1 else 0) := by
    simp only [← count]
    have t (j : Fin 33) : (l j w)^2 = ∑ a : Fin 11 × Fin 3, ∑ b : Fin 11 × Fin 3,
        w a.1 a.2 * w b.1 b.2 * (G.adjMatrix ℚ (e a).val (k.symm j).val *
          G.adjMatrix ℚ (e b).val (k.symm j).val) := by
      rw [sq]
      change (∑ a : Fin 11 × Fin 3, w a.1 a.2 * G.adjMatrix ℚ (e a).val (k.symm j).val) *
        (∑ b : Fin 11 × Fin 3, w b.1 b.2 * G.adjMatrix ℚ (e b).val (k.symm j).val) = _
      rw [sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [t]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
  rw [expand]
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq,
    mem_univ,ite_true]
  have s1 : ∑ a : Fin 11 × Fin 3, ∑ b : Fin 11 × Fin 3, w a.1 a.2 * w b.1 b.2 =
      (∑ b, ∑ i, w b i)^2 := by
    rw [sq,sum_mul_sum]
    simp only [Fintype.sum_prod_type,← sum_mul_sum]
    simp only [← mul_sum,← sum_mul]
  have s2 : ∑ a : Fin 11 × Fin 3, w a.1 a.2 * w a.1 a.2 * 6 = ∑ b, 6 * ∑ i, (w b i)^2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have s3 : ∑ a : Fin 11 × Fin 3, ∑ b : Fin 11 × Fin 3,
      (if a.1 = b.1 then w a.1 a.2 * w b.1 b.2 else 0) = ∑ b, (∑ i, w b i)^2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [sq,sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp
  rw [s1,s2,s3]
  ring

end Conway99.Correspondence
