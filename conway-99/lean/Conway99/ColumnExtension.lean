module

public import Conway99.ParityRank
public import Conway99.SquareImpulse
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {s : ℕ} {w : Fin s → V}

def Separated (G : _root_.SimpleGraph V) (w : Fin s → V) : Prop :=
  ∀ i j, i ≠ j → w i ≠ w j ∧ ¬ G.Adj (w i) (w j)

abbrev LessPairs (s : ℕ) := {p : Fin s × Fin s // p.1 < p.2}

def readRows (w : Fin s → V) : Matrix V V ℚ →ₗ[ℚ] (Fin s → V → ℚ) where
  toFun X i y := X (w i) y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowLaws (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) :
    Matrix V V ℚ →ₗ[ℚ] (Fin s → ℚ) × (LessPairs s → ℚ) where
  toFun X := (fun i => ∑ y, X (w i) y,fun p => shift G X (w p.1.1) (w p.1.2))
  map_add' X Y := by
    refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
    · simp only [Matrix.add_apply,sum_add_distrib,Prod.fst_add,Pi.add_apply]
    · simp only [map_add,Matrix.add_apply,Prod.snd_add,Pi.add_apply]
  map_smul' c X := by
    refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
    · simp only [Matrix.smul_apply,smul_eq_mul,← mul_sum,Prod.smul_fst,Pi.smul_apply,
        RingHom.id_apply]
    · simp only [map_smul,Matrix.smul_apply,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply]

def columnData (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) :
    Submodule ℚ (Fin s → V → ℚ) :=
  (signs G ⊓ LinearMap.ker (rowLaws G w)).map (readRows w)

def columnReadings (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) :
    Submodule ℚ (Fin s → V → ℚ) :=
  (squareSpace G).map (readRows w)

abbrev unfilledColumns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Fin s → V) :=
  ↥(columnData G w) ⧸ (columnReadings G w).comap (columnData G w).subtype

lemma readings_data (h : G.IsSRGWith 99 14 1 2) : columnReadings G w ≤ columnData G w := by
  rintro _ ⟨X,p,rfl⟩
  refine ⟨X,⟨p.1,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
  have z : shift G X = 0 := p.2.2
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · have t := congrFun (congrFun (shift_centered h z) (w i)) (w i)
    rw [Matrix.mul_apply] at t
    change ∑ y, X (w i) y = 0
    simpa [onesMatrix] using t
  · change shift G X _ _ = 0
    rw [z,Matrix.zero_apply]

lemma pairs_card (s : ℕ) : s + 2 * Fintype.card (LessPairs s) = s * s := by
  classical
  have a : #((univ : Finset (Fin s × Fin s)).filter fun p => p.1 < p.2) =
      #((univ : Finset (Fin s × Fin s)).filter fun p => p.2 < p.1) :=
    card_equiv (Equiv.prodComm _ _) (by simp)
  have b : #((univ : Finset (Fin s × Fin s)).filter fun p => p.1 = p.2) = s := by
    have t : ((univ : Finset (Fin s × Fin s)).filter fun p => p.1 = p.2) =
        univ.image fun i : Fin s => (i,i) := by
      ext ⟨i,j⟩
      simp only [mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq]
      exact ⟨fun e => ⟨i,rfl,e⟩,fun ⟨k,e,f⟩ => e.symm.trans f⟩
    rw [t,card_image_of_injective _ fun i j e => (Prod.mk.inj e).1,card_univ,Fintype.card_fin]
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin s × Fin s)))
    fun p => p.1 < p.2
  have d := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin s × Fin s)).filter fun p => ¬ p.1 < p.2) fun p => p.1 = p.2
  rw [filter_filter,filter_filter] at d
  have e : ((univ : Finset (Fin s × Fin s)).filter fun p => ¬ p.1 < p.2 ∧ p.1 = p.2) =
      univ.filter fun p => p.1 = p.2 := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun k => k.2,fun k => ⟨by rw [k]; exact lt_irrefl _,k⟩⟩
  have f : ((univ : Finset (Fin s × Fin s)).filter fun p => ¬ p.1 < p.2 ∧ ¬ p.1 = p.2) =
      univ.filter fun p => p.2 < p.1 := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun k => lt_of_le_of_ne (not_lt.mp k.1) (Ne.symm k.2),
      fun k => ⟨not_lt.mpr k.le,k.ne'⟩⟩
  rw [e,f,b] at d
  rw [card_univ,Fintype.card_prod,Fintype.card_fin] at c
  rw [Fintype.card_subtype]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Separated.inj (r : Separated G w) : Function.Injective w := fun i j e => by
  by_contra n
  exact (r i j n).1 e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Separated.far (r : Separated G w) (i j : Fin s) : ¬ G.Adj (w i) (w j) := by
  by_cases e : i = j
  · rw [e]; exact G.loopless.irrefl _
  · exact (r i j e).2

lemma impulse_laws (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (i : Fin s) {z : V}
    (m : z ∈ across G (w i)) (n : ∀ j, z ≠ w j) :
    ∃ X ∈ signs G, (∀ j, (rowLaws G w X).1 j = if j = i then 1 else 0) ∧
      ∀ p : LessPairs s, (rowLaws G w X).2 p =
        (if p.1.2 = i ∧ G.Adj (w p.1.1) z then 1 else 0) +
          if p.1.1 = i ∧ G.Adj (w p.1.2) z then 1 else 0 := by
  obtain ⟨u,v,q⟩ := circuit_of_across h m
  have nu (j : Fin s) : u ≠ w j := fun e => r.far i j (e ▸ q.2.2.1)
  have nv (j : Fin s) : v ≠ w j := fun e => r.far i j (e ▸ q.2.2.2.2.2.symm)
  have left (j : Fin s) (t : V) :
      impulse (w i) z u v (w j) t = if j = i ∧ t = z then 1 else 0 := by
    simp only [impulse,Matrix.sub_apply,Matrix.add_apply,Matrix.single_apply,nu j,nv j,n j,
      false_and,↓reduceIte,add_zero,sub_zero,r.inj.eq_iff,eq_comm (a := i),eq_comm (a := z)]
  have right (t : V) (j : Fin s) :
      impulse (w i) z u v t (w j) = if j = i ∧ t = z then 1 else 0 := by
    rw [(impulse_symm (w i) z u v).apply (w j) t,left]
  refine ⟨impulse (w i) z u v,impulse_signs h q,fun j => ?_,fun p => ?_⟩
  · change ∑ y, impulse (w i) z u v (w j) y = _
    simp only [left]
    by_cases e : j = i
    · simp [e]
    · simp [e]
  · change shift G (impulse (w i) z u v) (w p.1.1) (w p.1.2) = _
    rw [shift_apply,Matrix.add_apply,Matrix.add_apply,
      _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply]
    simp only [left,right]
    have o : ¬ (p.1.1 = i ∧ w p.1.2 = z) := fun k => n p.1.2 k.2.symm
    rw [ite_eq_right o,add_zero]
    congr 1
    · by_cases e : p.1.2 = i
      · simp [e]
      · simp [e]
    · by_cases e : p.1.1 = i
      · simp [e]
      · simp [e]

lemma Separated.shared (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) {i j : Fin s} (n : i ≠ j) :
    #(G.neighborFinset (w i) ∩ G.neighborFinset (w j)) = 2 :=
  two h (mem_across.mpr (r i j n))

lemma clear_vertex (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) (i : Fin s) :
    ∃ z ∈ across G (w i), (∀ j, z ≠ w j) ∧ ∀ j, ¬ G.Adj (w j) z := by
  let B := (univ.erase i).biUnion fun j =>
    insert (w j) (G.neighborFinset (w j) \ G.neighborFinset (w i))
  have c : #B ≤ 78 := by
    refine (card_biUnion_le_card_mul _ _ 13 fun j m => ?_).trans ?_
    · have n : j ≠ i := (mem_erase.mp m).1
      have a := card_sdiff_add_card_inter (G.neighborFinset (w j)) (G.neighborFinset (w i))
      rw [r.shared h n,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq] at a
      have b := card_insert_le (w j) (G.neighborFinset (w j) \ G.neighborFinset (w i))
      omega
    · rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      omega
  obtain ⟨z,m,o⟩ := exists_mem_notMem_of_card_lt_card
    (show #B < #(across G (w i)) by rw [count_across h]; omega)
  have t := mem_across.mp m
  have u (j : Fin s) (n : j ≠ i) : z ≠ w j ∧ ¬ G.Adj (w j) z := by
    have k : z ∉ insert (w j) (G.neighborFinset (w j) \ G.neighborFinset (w i)) := fun k =>
      o (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨n,mem_univ _⟩,k⟩)
    simp only [mem_insert,mem_sdiff,_root_.SimpleGraph.mem_neighborFinset,not_or,not_and,
      not_not] at k
    exact ⟨k.1,fun e => t.2 (k.2 e)⟩
  refine ⟨z,m,fun j => ?_,fun j => ?_⟩
  · by_cases n : j = i
    · rw [n]; exact t.1.symm
    · exact (u j n).1
  · by_cases n : j = i
    · rw [n]; exact t.2
    · exact (u j n).2

lemma private_vertex (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) {i j : Fin s}
    (n : i ≠ j) : ∃ z ∈ across G (w i), (∀ k, z ≠ w k) ∧ ∀ k, G.Adj (w k) z ↔ k = j := by
  let B := (univ.erase j).biUnion fun k => G.neighborFinset (w j) ∩ G.neighborFinset (w k)
  have c : #B ≤ 12 := by
    refine (card_biUnion_le_card_mul _ _ 2 fun k m => ?_).trans ?_
    · exact (r.shared h (mem_erase.mp m).1.symm).le
    · rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
      omega
  obtain ⟨z,m,o⟩ := exists_mem_notMem_of_card_lt_card
    (show #B < #(G.neighborFinset (w j)) by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq]; omega)
  have e : G.Adj (w j) z := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  have a (k : Fin s) : G.Adj (w k) z ↔ k = j := by
    refine ⟨fun f => by_contra fun g => o ?_,fun f => f ▸ e⟩
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨g,mem_univ _⟩,mem_inter.mpr
      ⟨m,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr f⟩⟩
  have b (k : Fin s) : z ≠ w k := fun f => r.far j k (f ▸ e)
  exact ⟨z,mem_across.mpr ⟨(b i).symm,fun f => n ((a i).mp f)⟩,b,a⟩

lemma laws_onto (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    (signs G).map (rowLaws G w) = ⊤ := by
  classical
  let M := (signs G).map (rowLaws G w)
  have one (i : Fin s) : ((Pi.single i 1,0) : (Fin s → ℚ) × (LessPairs s → ℚ)) ∈ M := by
    obtain ⟨z,m,n,f⟩ := clear_vertex h r l i
    obtain ⟨X,p,a,b⟩ := impulse_laws h r i m n
    refine ⟨X,p,Prod.ext (funext fun j => ?_) (funext fun q => ?_)⟩
    · change _ = (Pi.single i 1 : Fin s → ℚ) j
      rw [a,Pi.single_apply]
    · rw [b]
      simp [f]
  have two (p : LessPairs s) : ((0,Pi.single p 1) : (Fin s → ℚ) × (LessPairs s → ℚ)) ∈ M := by
    obtain ⟨z,m,n,f⟩ := private_vertex h r l (ne_of_lt p.2)
    obtain ⟨X,k,a,b⟩ := impulse_laws h r p.1.1 m n
    have t : rowLaws G w X ∈ M := ⟨X,k,rfl⟩
    have u := M.sub_mem t (one p.1.1)
    convert u using 1
    refine Prod.ext (funext fun j => ?_) (funext fun q => ?_)
    · change 0 = (rowLaws G w X).1 j - (Pi.single p.1.1 1 : Fin s → ℚ) j
      rw [a,Pi.single_apply,sub_self]
    · change (Pi.single p 1 : LessPairs s → ℚ) q = (rowLaws G w X).2 q - 0
      rw [b,sub_zero,Pi.single_apply]
      simp only [f]
      have o : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun k => by
        have c := q.2
        rw [k.1,k.2] at c
        exact lt_asymm c p.2
      rw [ite_eq_right o,zero_add]
      have e : (q = p) = (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
        propext (Subtype.ext_iff.trans Prod.ext_iff)
      simp only [e]
  refine eq_top_iff.mpr fun ⟨α,β⟩ _ => ?_
  have c : ((α,β) : (Fin s → ℚ) × (LessPairs s → ℚ)) =
      ∑ i, α i • ((Pi.single i 1,0) : (Fin s → ℚ) × (LessPairs s → ℚ)) +
        ∑ p, β p • ((0,Pi.single p 1) : (Fin s → ℚ) × (LessPairs s → ℚ)) := by
    refine Prod.ext (funext fun j => ?_) (funext fun q => ?_)
    · simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [c]
  exact M.add_mem (M.sum_mem fun i _ => M.smul_mem _ (one i))
    (M.sum_mem fun p _ => M.smul_mem _ (two p))

lemma rows_dimension (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) :
    finrank ℚ ((signs G).map (readRows w)) + Fintype.card (LessPairs s) = 84 * s := by
  classical
  let T := Σ i : Fin s, across G (w i)
  have ct : Fintype.card T = 84 * s := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,count_across h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  let ev : (Fin s → V → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun F t => F t.1 t.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have far {i j : Fin s} (n : i ≠ j) : w j ∈ across G (w i) := mem_across.mpr (r i j n)
  let σ : (T → ℚ) →ₗ[ℚ] (LessPairs s → ℚ) :=
    { toFun := fun f p => f ⟨p.1.1,w p.1.2,far (ne_of_lt p.2)⟩ -
        f ⟨p.1.2,w p.1.1,far (ne_of_gt p.2)⟩
      map_add' := fun f g => by funext p; simp only [Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext p
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }
  have onto : LinearMap.range σ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun g => ?_
    let f : T → ℚ := fun t => ∑ p : LessPairs s, if t.1 = p.1.1 ∧ (t.2 : V) = w p.1.2 then g p else 0
    refine ⟨f,funext fun p => ?_⟩
    change f _ - f _ = g p
    have a : f ⟨p.1.1,w p.1.2,far (ne_of_lt p.2)⟩ = g p := by
      change (∑ q : LessPairs s, if p.1.1 = q.1.1 ∧ w p.1.2 = w q.1.2 then g q else 0) = _
      rw [sum_eq_single p]
      · simp
      · intro q _ n
        refine ite_eq_right fun k => n (Subtype.ext (Prod.ext k.1.symm (r.inj k.2).symm))
      · intro n; exact (n (mem_univ _)).elim
    have b : f ⟨p.1.2,w p.1.1,far (ne_of_gt p.2)⟩ = 0 := by
      refine sum_eq_zero fun q _ => ite_eq_right fun k => ?_
      have c := q.2
      rw [← k.1,← r.inj k.2] at c
      exact lt_asymm c p.2
    rw [a,b,sub_zero]
  let D := (signs G).map (readRows w)
  have image : D.map ev = LinearMap.ker σ := by
    ext f
    constructor
    · rintro ⟨_,⟨X,p,rfl⟩,rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun q => ?_)
      change X (w q.1.1) (w q.1.2) - X (w q.1.2) (w q.1.1) = 0
      rw [p.symm.apply (w q.1.2) (w q.1.1),sub_self]
    · intro m
      have same {i j : Fin s} (n : i ≠ j) : f ⟨i,w j,far n⟩ = f ⟨j,w i,far n.symm⟩ := by
        have t (p : LessPairs s) := congrFun (LinearMap.mem_ker.mp m) p
        rcases lt_or_gt_of_ne n with l | l
        · exact sub_eq_zero.mp (t ⟨(i,j),l⟩)
        · exact (sub_eq_zero.mp (t ⟨(j,i),l⟩)).symm
      let c (y : V) : ℚ := if ∃ j, y = w j then 2 else 4
      let B : Matrix V V ℚ := Matrix.of fun a b => ∑ i : Fin s,
        if k : a = w i ∧ b ∈ across G (w i) then f ⟨i,b,k.2⟩ * c b else 0
      have row (i : Fin s) {y : V} (k : y ∈ across G (w i)) : B (w i) y = f ⟨i,y,k⟩ * c y := by
        change (∑ j : Fin s, _) = _
        rw [sum_eq_single i]
        · exact dite_eq_left ⟨rfl,k⟩
        · intro j _ n
          exact dite_eq_right fun t => n (r.inj t.1).symm
        · intro n; exact (n (mem_univ _)).elim
      have zero {a : V} (n : ∀ i, a ≠ w i) (b : V) : B a b = 0 := by
        change (∑ i : Fin s, _) = _
        exact sum_eq_zero fun i _ => dite_eq_right fun t => n i t.1
      let X := signProjection G B
      have mX : X ∈ signs G := (sign_proj h).map_mem _
      refine ⟨readRows w X,⟨X,mX,rfl⟩,funext fun ⟨i,y,k⟩ => ?_⟩
      change X (w i) y = f ⟨i,y,k⟩
      obtain ⟨u,v,q⟩ := circuit_of_across h k
      have nu (j : Fin s) : u ≠ w j := fun e => r.far i j (e ▸ q.2.2.1)
      have nv (j : Fin s) : v ≠ w j := fun e => r.far i j (e ▸ q.2.2.2.2.2.symm)
      change signProjection G B (w i) y = _
      rw [sign_circuit h B q,row i k,zero nu,zero nv]
      by_cases e : ∃ j, y = w j
      · obtain ⟨j,rfl⟩ := e
        have n : i ≠ j := fun e => (mem_across.mp k).1 (congrArg w e)
        have ci (a : Fin s) : c (w a) = 2 := ite_eq_left ⟨a,rfl⟩
        rw [row j (far n.symm),ci,ci,← same n]
        ring
      · have ci : c y = 4 := ite_eq_right e
        rw [zero (fun j t => e ⟨j,t⟩),ci]
        ring
  have a := image_dimension D ev
  have b : D ⊓ LinearMap.ker ev = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨X,p,rfl⟩,k⟩
    refine (Submodule.mem_bot _).mpr (funext fun i => funext fun y => ?_)
    change X (w i) y = 0
    by_cases m : y ∈ across G (w i)
    · exact congrFun (LinearMap.mem_ker.mp k) ⟨i,y,m⟩
    by_cases e : w i = y
    · rw [← e]; exact p.diag _
    · exact p.edge (by_contra fun f => m (mem_across.mpr ⟨e,f⟩))
  have d := LinearMap.finrank_range_add_finrank_ker σ
  rw [onto,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,ct] at d
  rw [b,finrank_bot,image] at a
  change finrank ℚ D + _ = _
  omega

omit [DecidableEq V] in
lemma column_split :
    finrank ℚ (columnData G w) + finrank ℚ ((signs G).map (rowLaws G w)) =
      finrank ℚ ((signs G).map (readRows w)) := by
  let K := signs G ⊓ LinearMap.ker (rowLaws G w)
  have a := image_dimension (signs G) (rowLaws G w)
  have b := image_dimension (signs G) (readRows w)
  have c := image_dimension K (readRows w)
  have e : K ⊓ LinearMap.ker (readRows w) = signs G ⊓ LinearMap.ker (readRows w) := by
    ext X
    refine ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,LinearMap.mem_ker.mpr ?_⟩,k.2⟩⟩
    have p : Opposed G X := k.1
    have z (i : Fin s) (y : V) : X (w i) y = 0 :=
      congrFun (congrFun (LinearMap.mem_ker.mp k.2) i) y
    refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
    · exact sum_eq_zero fun y _ => z i y
    · change shift G X _ _ = 0
      rw [shift_apply,Matrix.add_apply,Matrix.add_apply,
        _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,z,
        sum_eq_zero fun t _ => z _ t,
        sum_eq_zero fun t _ => (p.symm.apply (w q.1.2) t).trans (z _ t)]
      ring
  rw [e] at c
  change finrank ℚ (columnData G w) + _ = finrank ℚ K at c
  change _ + finrank ℚ K = _ at a
  omega

theorem column_law (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    finrank ℚ (columnData G w) + s * s = 84 * s := by
  have a := column_split (G := G) (w := w)
  have b := rows_dimension h r
  have c := pairs_card s
  rw [laws_onto h r l,finrank_top,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at a
  omega

theorem column_ceiling (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    finrank ℚ (columnReadings G w) + s * s ≤ 84 * s := by
  have a := Submodule.finrank_mono (readings_data h (w := w))
  have b := column_law h r l
  omega

theorem column_bound (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    84 * s ≤ s * s + finrank ℚ (squareSpace G) + finrank ℚ (unfilledColumns G w) := by
  have a := Submodule.finrank_quotient_add_finrank
    ((columnReadings G w).comap (columnData G w).subtype)
  have b : finrank ℚ ((columnReadings G w).comap (columnData G w).subtype) =
      finrank ℚ (columnReadings G w) := by
    rw [← Submodule.finrank_map_subtype_eq (columnData G w),Submodule.map_comap_subtype,
      inf_eq_right.mpr (readings_data h)]
  have c := column_law h r l
  have d : finrank ℚ (columnReadings G w) ≤ finrank ℚ (squareSpace G) :=
    Submodule.finrank_map_le _ _
  change finrank ℚ (unfilledColumns G w) + _ = _ at a
  omega

theorem column_need (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 7) :
    84 * s + finrank ℚ (edgeKernel G) ≤
      s * s + 298 + finrank ℚ (periodSpace G) + finrank ℚ (unfilledColumns G w) := by
  have a := column_bound h r l
  have b := period_rank h
  omega

lemma separated_exists (h : G.IsSRGWith 99 14 1 2) (n : ℕ) (l : n ≤ 7) :
    ∃ w : Fin n → V, Separated G w := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ n k =>
    obtain ⟨w,r⟩ := k (by omega)
    let B := univ.biUnion fun i => insert (w i) (G.neighborFinset (w i))
    have c : #B ≤ 90 := by
      refine (card_biUnion_le_card_mul _ _ 15 fun i _ => ?_).trans ?_
      · have a := card_insert_le (w i) (G.neighborFinset (w i))
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq] at a
        exact a
      · rw [card_univ,Fintype.card_fin]
        omega
    obtain ⟨x,_,o⟩ := exists_mem_notMem_of_card_lt_card
      (show #B < #(univ : Finset V) by rw [card_univ,h.card]; omega)
    have f (i : Fin n) : x ≠ w i ∧ ¬ G.Adj (w i) x := by
      have t : x ∉ insert (w i) (G.neighborFinset (w i)) := fun t =>
        o (mem_biUnion.mpr ⟨i,mem_univ _,t⟩)
      simpa only [mem_insert,_root_.SimpleGraph.mem_neighborFinset,not_or] using t
    refine ⟨Fin.cons x w,fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro n
    · exact (n rfl).elim
    · simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨(f j).1,fun e => (f j).2 e.symm⟩
    · simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨(f i).1.symm,(f i).2⟩
    · simp only [Fin.cons_succ]
      exact r i j fun e => n (congrArg Fin.succ e)

theorem seven_columns (h : G.IsSRGWith 99 14 1 2) :
    ∃ w : Fin 7 → V, Separated G w ∧ finrank ℚ (columnData G w) = 539 ∧
      539 ≤ finrank ℚ (squareSpace G) + finrank ℚ (unfilledColumns G w) := by
  obtain ⟨w,r⟩ := separated_exists h 7 le_rfl
  have a := column_law h r le_rfl
  have b := column_bound h r le_rfl
  exact ⟨w,r,by omega,by omega⟩

theorem seven_filled (h : G.IsSRGWith 99 14 1 2) {w : Fin 7 → V} (r : Separated G w)
    (u : finrank ℚ (unfilledColumns G w) ≤ 39) : 500 ≤ finrank ℚ (squareSpace G) := by
  have b := column_bound h r le_rfl
  omega

theorem four_filled (h : G.IsSRGWith 99 14 1 2) {w : Fin 4 → V} (r : Separated G w)
    (u : finrank ℚ (unfilledColumns G w) = 0) : 320 ≤ finrank ℚ (squareSpace G) ∧
      22 + finrank ℚ (edgeKernel G) ≤ finrank ℚ (periodSpace G) := by
  have a := column_bound h r (by norm_num)
  have b := column_need h r (by norm_num)
  omega

theorem few_columns (h : G.IsSRGWith 99 14 1 2) (r : Separated G w) (l : s ≤ 6) :
    finrank ℚ (columnReadings G w) ≤ 468 := by
  have a := column_ceiling h r (by omega)
  interval_cases s <;> omega

end Conway99.Correspondence
