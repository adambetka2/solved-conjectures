module

public import Conway99.CubeLoss
public import Conway99.GridTrade

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs prism_count)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j : V} {a b d : G.Dart} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "L" => shift G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "q" => starInverse G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "P_d" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E_d" => flipSum G
local notation "M_d" => endSum G

theorem return_mass_prisms (h : G.IsSRGWith 99 14 1 2) :
    returnMass G = 24 * ((prismPairs G).card : ℚ) := by
  have m (b : G.Dart) : ∑ a, once b a * tipContact h b a =
      2 * ∑ a ∈ (parallel G).neighborFinset b, tipContact h b a :=
    once_dots _ _ fun a => by rw [tipContact,tipContact,tip_flip]
  have r := prism_mass h
  simp only [dartPair,m,← mul_sum] at r
  have s : (∑ b : G.Dart, ∑ a ∈ (parallel G).neighborFinset b, tipContact h b a) =
      aroundSum G (prismWalk G) := by
    have k (b : G.Dart) :
        (∑ a ∈ (parallel G).neighborFinset b, tipContact h b a) =
          ∑ a : G.Dart, if (parallel G).Adj b a then tipContact h b a else 0 := by
      rw [← sum_filter,_root_.SimpleGraph.neighborFinset_eq_filter]
    simp only [k]
    rw [sum_comm]
    have t1 (a : G.Dart) :
        (∑ b : G.Dart, if (parallel G).Adj b a then tipContact h b a else 0) =
          ∑ x, ∑ v, if circuit G x a.fst a.snd v then prismWalk G x a.fst a.snd v else 0 := by
      have step_b (b : G.Dart) :
          (if (parallel G).Adj b a then tipContact h b a else 0) =
            if circuit G b.fst a.fst a.snd b.snd then
              prismWalk G b.fst a.fst a.snd b.snd else 0 := by
        have c : (parallel G).Adj b a ↔ circuit G b.fst a.fst a.snd b.snd := by
          rw [square_iff]
          exact ⟨fun w => w.rev,fun w => w.rev⟩
        by_cases w : circuit G b.fst a.fst a.snd b.snd
        · rw [ite_eq_left w,ite_eq_left (c.mpr w),
            prism_walk h w (tip_left h a) (tip_right h a) (tip_left h b) (tip_right h b),
            tipContact]
        · rw [ite_eq_right w,ite_eq_right fun p => w (c.mp p)]
      simp only [step_b]
      rw [dart_totals G (fun x v =>
        if circuit G x a.fst a.snd v then prismWalk G x a.fst a.snd v else 0)]
      refine sum_congr rfl fun x _ => ?_
      exact sum_subset (subset_univ (G.neighborFinset x)) fun v _ n =>
        ite_eq_right fun w => n (by simpa using w.2.2.2.2.2.symm)
    simp only [t1]
    rw [dart_totals G (fun u y =>
      ∑ x, ∑ v, if circuit G x u y v then prismWalk G x u y v else 0)]
    have t2 (u : V) :
        (∑ y ∈ G.neighborFinset u,
          ∑ x, ∑ v, if circuit G x u y v then prismWalk G x u y v else 0) =
        ∑ x, ∑ y, ∑ v, if circuit G x u y v then prismWalk G x u y v else 0 := by
      rw [sum_subset (subset_univ (G.neighborFinset u)) fun y _ n =>
        sum_eq_zero fun x _ => sum_eq_zero fun v _ =>
          ite_eq_right fun w => n (by simpa using w.2.2.2.1)]
      exact sum_comm
    simp only [t2]
    rw [aroundSum]
    exact sum_comm
  rw [← r,s,prism_around h]
  ring

lemma trim_opposite_trace (h : G.IsSRGWith 99 14 1 2) : tr (Q ∘ₗ O) = 0 := by
  rw [trace_entries]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases e : G.Adj x y
  · obtain ⟨z,f,g⟩ := Diagonal.triangle h e
    rw [LinearMap.comp_apply,trim_apply h _ e f g,opposite_half,opposite_single e e,
      opposite_single e g,opposite_single e f]
    have c1 : ¬ circuit G x x y y := fun p => G.loopless.irrefl x p.2.2.1
    have c2 : ¬ circuit G x y x y := fun p => p.1 rfl
    have c3 : ¬ circuit G y x y z := fun p => p.1 rfl
    have c4 : ¬ circuit G y y x z := fun p => G.loopless.irrefl y p.2.2.1
    have c5 : ¬ circuit G x x y z := fun p => G.loopless.irrefl x p.2.2.1
    have c6 : ¬ circuit G x y x z := fun p => p.1 rfl
    simp [c1,c2,c3,c4,c5,c6]
  · rw [LinearMap.comp_apply,single_off e,map_zero,Matrix.zero_apply]

noncomputable def trimMatrix (h : G.IsSRGWith 99 14 1 2) : Matrix V G.Dart ℚ :=
  (1/3 : ℚ) • ((2 : ℚ) • endSum G - tripleSum h)

lemma trim_matrix_apply (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) (b : G.Dart) :
    ((trimMatrix h)ᵀ *ᵥ g) b = Q (endpoints V g) b.fst b.snd := by
  rw [trim_endpoints h g b.adj (tip_left h b) (tip_right h b),trimMatrix,transpose_smul,
    transpose_sub,transpose_smul,smul_mulVec,sub_mulVec,smul_mulVec]
  have e1 : (M_dᵀ *ᵥ g) b = g b.fst + g b.snd := by
    simp [mulVec,dotProduct,endSum,add_mul,sum_add_distrib]
  have e2 : ((tripleSum h)ᵀ *ᵥ g) b = g b.fst + g b.snd + 2 * g (tip h b) := by
    have t (i : V) : tripleSum h i b =
        ((if i = b.fst then 1 else 0) + if i = b.snd then 1 else 0) +
          2 * if i = tip h b then 1 else 0 := by
      rw [tripleSum,ends_turn,endSum,of_apply]
    simp only [mulVec,dotProduct,transpose_apply,t,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    simp
  simp only [Pi.smul_apply,Pi.sub_apply,e1,e2,smul_eq_mul]
  ring

lemma opposite_on_darts (s : X.IsSymm) (z : ∀ ⦃i j⦄, ¬ G.Adj i j → X i j = 0) (b : G.Dart) :
    O X b.fst b.snd = (P_d *ᵥ onDarts G X) b := by
  have m : M X = X := half_fixed s z
  rw [opposite_apply X b.adj,m,_root_.SimpleGraph.adjMatrix_mulVec_apply]
  have k : (∑ a ∈ (parallel G).neighborFinset b, onDarts G X a) =
      ∑ a : G.Dart, if circuit G b.fst a.fst a.snd b.snd then X a.fst a.snd else 0 := by
    rw [_root_.SimpleGraph.neighborFinset_eq_filter,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    have c : (parallel G).Adj b a ↔ circuit G b.fst a.fst a.snd b.snd := by
      rw [square_iff]
      exact ⟨fun p => p.rev,fun p => p.rev⟩
    exact if_congr c rfl rfl
  rw [k,dart_totals G (fun i j => if circuit G b.fst i j b.snd then X i j else 0)]
  refine sum_congr rfl fun u _ => ?_
  symm
  exact sum_subset (subset_univ (G.neighborFinset u)) fun v _ n =>
    ite_eq_right fun p => n (by simpa using p.2.2.2.1)

lemma trim_opposite_loads (h : G.IsSRGWith 99 14 1 2) (g : V → ℚ) :
    ℓ (Q (O (Q (endpoints V g)))) =
      ((1/2 : ℚ) • (trimMatrix h * (P_d * (trimMatrix h)ᵀ))) *ᵥ g := by
  let Y := Q (endpoints V g)
  have eq_dot (f : V → ℚ) :
      f ⬝ᵥ ℓ (Q (O Y)) = f ⬝ᵥ (((1/2 : ℚ) • (trimMatrix h * (P_d * (trimMatrix h)ᵀ))) *ᵥ g) := by
    have a : 2 * (f ⬝ᵥ ℓ (Q (O Y))) = entryPair (Q (endpoints V f)) (O Y) := by
      have qt (U W : Matrix V V ℚ) : entryPair (Q U) W = entryPair U (Q W) := by
        rw [dual_pair,trim_dual]
      rw [← endpoint_loads f (trim_symm (O Y)),← qt]
    have b : entryPair (Q (endpoints V f)) (O Y) =
        ∑ d : G.Dart, ((trimMatrix h)ᵀ *ᵥ f) d * (P_d *ᵥ ((trimMatrix h)ᵀ *ᵥ g)) d := by
      rw [entryPair]
      have row (i : V) :
          (∑ j, Q (endpoints V f) i j * O Y i j) =
            ∑ j ∈ G.neighborFinset i, Q (endpoints V f) i j * O Y i j :=
        (sum_subset (subset_univ _) fun j _ n => by
          rw [trim_off _ (by simpa using n),zero_mul]).symm
      simp only [row]
      rw [← dart_totals G (fun i j => Q (endpoints V f) i j * O Y i j)]
      refine sum_congr rfl fun d _ => ?_
      rw [trim_matrix_apply h f d,opposite_on_darts (trim_symm _) (fun _ _ => trim_off _) d]
      congr 2
      funext e
      exact (trim_matrix_apply h g e).symm
    have c : (∑ d : G.Dart, ((trimMatrix h)ᵀ *ᵥ f) d * (P_d *ᵥ ((trimMatrix h)ᵀ *ᵥ g)) d) =
        f ⬝ᵥ ((trimMatrix h * (P_d * (trimMatrix h)ᵀ)) *ᵥ g) := by
      change ((trimMatrix h)ᵀ *ᵥ f) ⬝ᵥ (P_d *ᵥ ((trimMatrix h)ᵀ *ᵥ g)) = _
      symm
      rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
    linarith only [a,b,c]
  funext i
  have d := eq_dot (Pi.single i 1)
  simpa using d

lemma ones_trim_matrix (h : G.IsSRGWith 99 14 1 2) : J * trimMatrix h = 0 := by
  ext i b
  rw [trimMatrix,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.zero_apply]
  have e1 : (J * M_d) i b = 2 := by
    simp [Matrix.mul_apply,onesMatrix,endSum,sum_add_distrib]
    norm_num
  have e2 : (J * tripleSum h) i b = 4 := by
    have t (k : V) : tripleSum h k b =
        ((if k = b.fst then 1 else 0) + if k = b.snd then 1 else 0) +
          2 * if k = tip h b then 1 else 0 := by
      rw [tripleSum,ends_turn,endSum,of_apply]
    simp only [Matrix.mul_apply,onesMatrix,of_apply,one_mul,t,sum_add_distrib,← mul_sum]
    simp
    norm_num
  rw [e1,e2]
  simp only [smul_eq_mul]
  norm_num

lemma trim_opposite_gram (h : G.IsSRGWith 99 14 1 2) :
    (9 : ℚ) • (trimMatrix h * (P_d * (trimMatrix h)ᵀ)) =
      (32 : ℚ) • 1 + (32 : ℚ) • A - (32 : ℚ) • J + tripleTrace h := by
  have mpm : M_d * (P_d * M_dᵀ) =
      ((28 : ℚ) • 1 + (2 : ℚ) • A) * A - ((28 : ℚ) • 1 + (6 : ℚ) • A) := by
    rw [parallel_ends h,Matrix.mul_sub,← Matrix.mul_assoc M_d,ends_gram h,← Matrix.mul_assoc M_d,
      turned_gram h]
  have mpt : M_d * (P_d * (tripleSum h)ᵀ) =
      ((28 : ℚ) • 1 + (6 : ℚ) • A) * A - (84 : ℚ) • 1 - (10 : ℚ) • A := by
    have tc := congrArg transpose (turned_cross h)
    simp only [transpose_sub,transpose_mul,transpose_add,transpose_smul,transpose_one,
      turn_transpose,transpose_transpose,TriangleForest.adjMatrix_transpose]
      at tc
    have sym : A * ((28 : ℚ) • 1 + (6 : ℚ) • A) = ((28 : ℚ) • 1 + (6 : ℚ) • A) * A := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
        Matrix.one_mul]
    rw [tripleSum,transpose_mul,turn_transpose]
    have assoc_eq : M_d * (P_d * (turnSum h * M_dᵀ)) = M_d * P_d * turnSum h * M_dᵀ := by
      simp only [Matrix.mul_assoc]
    rw [assoc_eq,tc,sym]
  have tpm : tripleSum h * (P_d * M_dᵀ) =
      ((28 : ℚ) • 1 + (6 : ℚ) • A) * A - (84 : ℚ) • 1 - (10 : ℚ) • A := by
    rw [tripleSum,Matrix.mul_assoc M_d,turned_cross h]
  have tpt : tripleSum h * (P_d * (tripleSum h)ᵀ) = tripleTrace h := rfl
  simp only [trimMatrix,transpose_smul,transpose_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sub_mul,Matrix.mul_sub,mpm,mpt,tpm,tpt]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,adjMatrix_sq_rat h]
  module

theorem thin_opposite_exact (h : G.IsSRGWith 99 14 1 2) :
    tr (Θ ∘ₗ O) = -28 - returnMass G / 594 := by
  have q_eq : q = (5/22 : ℚ) • 1 + (1/66 : ℚ) • A - (29/6534 : ℚ) • J := by
    ext i j
    rw [star_entry]
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,onesMatrix,
      Matrix.of_apply,smul_eq_mul]
    split_ifs <;> ring
  have st : tr (starPart G ∘ₗ O) = 28 + returnMass G / 594 := by
    let R := trimMatrix h * (P_d * (trimMatrix h)ᵀ)
    have c : (starInverse G).mulVecLin ∘ₗ ℓ ∘ₗ Q ∘ₗ O ∘ₗ Q ∘ₗ endpoints V =
        (q * ((1/2 : ℚ) • R)).mulVecLin := by
      apply LinearMap.ext
      intro g
      simp only [LinearMap.comp_apply,mulVecLin_apply,trim_opposite_loads h g,mulVec_mulVec]
      rfl
    have jr : J * R = 0 := by
      dsimp only [R]
      rw [← Matrix.mul_assoc,ones_trim_matrix h,Matrix.zero_mul]
    have r_eq : R = (1/9 : ℚ) • ((32 : ℚ) • 1 + (32 : ℚ) • A - (32 : ℚ) • J + tripleTrace h) := by
      dsimp only [R]
      rw [← trim_opposite_gram h,smul_smul]
      norm_num
    have o1 : (1 : Matrix V V ℚ).trace = 99 := by rw [trace_one,h.card]; norm_num
    rw [starPart,LinearMap.comp_assoc,LinearMap.trace_comp_comm']
    simp only [LinearMap.comp_assoc] at c ⊢
    rw [c,Matrix.trace_mulVecLin_eq,q_eq]
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,jr,smul_zero,
      sub_zero,Matrix.one_mul]
    rw [r_eq]
    simp only [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,adjMatrix_sq_rat h,
      adjMatrix_mul_ones h,smul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul,o1,
      adjMatrix_trace,onesMatrix_trace h,triple_trace h,triple_adjacent h]
    ring
  rw [thinProjection,LinearMap.sub_comp,map_sub,trim_opposite_trace h,st]
  ring

theorem thin_opposite_prisms (h : G.IsSRGWith 99 14 1 2) :
    tr (Θ ∘ₗ O) = -28 - 4 / 99 * ((prismPairs G).card : ℚ) := by
  rw [thin_opposite_exact h,return_mass_prisms h]
  ring

theorem thin_opposite_window (h : G.IsSRGWith 99 14 1 2) :
    -2056 / 33 ≤ tr (Θ ∘ₗ O) ∧ tr (Θ ∘ₗ O) ≤ -28 := by
  have p : ((prismPairs G).card : ℚ) ≤ 849 := by exact_mod_cast Conway99.Cells.prism_cap h
  have n : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  rw [thin_opposite_prisms h]
  constructor <;> linarith

lemma thin_off_zero (p : Thin G X) (e : ¬ G.Adj i j) : X i j = 0 := by
  by_cases d : i = j
  · exact d ▸ p.diag i
  · exact p.close.2 d e

omit [DecidableEq V] in
lemma thin_shift_diag (p : Thin G X) (i : V) : L X i i = 0 := by
  have r : (X * A) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply,p.zero i]
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.close.1,r,p.diag i]
  norm_num

lemma thin_shift_edge (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) (e : G.Adj i j) :
    L X i j = 0 := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  have tri := p.triangle e a b
  rw [p.close.1.apply i z] at tri
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.close.1,
    close_common p.close (fun _ => p.diag j),close_common p.close (fun _ => p.diag i),
    triangle_common h e a b,triangle_common h e.symm b a,sum_singleton,sum_singleton]
  linarith only [tri]

lemma thin_square_adj (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) :
    (A * (X * X)).trace = -(entryPair X X / 2) := by
  have z : entryPair X (L X) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [thin_shift_edge h p e,mul_zero]
    · rw [thin_off_zero p e,zero_mul]
  have t : entryPair X (L X) = 2 * (A * (X * X)).trace + entryPair X X := by
    rw [entry_trace p.close.1,entry_trace p.close.1,shift_apply,Matrix.mul_add,Matrix.mul_add,
      trace_add,trace_add,← Matrix.mul_assoc X A X,trace_mul_comm (X * A) X,← Matrix.mul_assoc,
      trace_mul_comm (X * X) A]
    ring
  linarith only [z,t]

lemma thin_sandwich_diag (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) (i : V) :
    (A * X * A) i i = 0 := by
  rw [Matrix.mul_assoc,_root_.SimpleGraph.adjMatrix_mul_apply]
  have step (u : V) (m : u ∈ G.neighborFinset i) :
      (X * A) u i = -X i u - ∑ z ∈ Diagonal.common G i u, X i z := by
    have e : G.Adj i u := by simpa using m
    obtain ⟨z,a,b⟩ := Diagonal.triangle h e
    have tri := p.triangle e a b
    rw [p.close.1.apply i z] at tri
    rw [close_common p.close (fun _ => p.diag u),triangle_common h e.symm b a,
      triangle_common h e a b,sum_singleton,sum_singleton]
    linarith only [tri]
  rw [sum_congr rfl step,sum_sub_distrib,sum_neg_distrib,third_sum h (fun z => X i z) i,p.zero i]
  norm_num

lemma thin_sandwich_edge (p : Thin G X) (e : G.Adj i j) :
    (A * X * A) i j = O X i j - X i j := by
  have m : M X = X := half_fixed p.close.1 (fun _ _ => thin_off_zero p)
  have s : (A * X * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,p.close.1.eq,Matrix.mul_assoc]
  have h1 : M (sandwich G X) i j = (A * X * A) i j := by
    rw [half_edge _ e,sandwich_apply,s.apply i j]
    ring
  have r := congrFun (congrFun (opposite_parts (G := G) X) i) j
  rw [m,thin_zero_loads p,map_zero,map_zero,sub_zero,Matrix.add_apply,h1] at r
  linarith only [r]

theorem thin_sandwich_energy (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) :
    entryPair (A * X * A) (A * X * A) = 155 * entryPair X X + entryPair X (O X) := by
  have s : (A * X * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,p.close.1.eq,Matrix.mul_assoc]
  have xj : X * J = 0 := by
    ext i j
    rw [loads_ones,thin_zero_loads p,Pi.zero_apply,Matrix.zero_apply]
  have jx : J * X = 0 := by
    have t := congrArg transpose xj
    rwa [transpose_mul,onesMatrix_transpose,p.close.1.eq,transpose_zero] at t
  have abab : (X * (A * X * A)).trace = entryPair X (O X) - entryPair X X := by
    rw [← entry_trace p.close.1]
    have t : entryPair X (A * X * A) = entryPair X (O X - X) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases e : G.Adj i j
      · rw [thin_sandwich_edge p e,Matrix.sub_apply]
      · rw [thin_off_zero p e,zero_mul,zero_mul]
    rw [t,entry_sub_right]
  have lhs : entryPair (A * X * A) (A * X * A) =
      144 * (X * X).trace - 24 * (A * (X * X)).trace + (X * (A * X * A)).trace := by
    rw [entry_trace s]
    have cyc : ((A * X * A) * (A * X * A)).trace = ((A * A) * X * (A * A) * X).trace := by
      rw [trace_mul_comm (A * X * A) (A * X * A)]
      have step : (A * X * A) * (A * X * A) = A * ((X * (A * A) * X) * A) := by
        simp only [Matrix.mul_assoc]
      rw [step,trace_mul_comm A ((X * (A * A) * X) * A)]
      have step2 : ((X * (A * A) * X) * A) * A = X * ((A * A) * X * (A * A)) := by
        simp only [Matrix.mul_assoc]
      rw [step2,trace_mul_comm X ((A * A) * X * (A * A))]
    rw [cyc,adjMatrix_sq_rat h]
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc,jx,xj,Matrix.zero_mul,
      Matrix.mul_zero,smul_zero,add_zero,trace_add,trace_sub,trace_smul,smul_eq_mul]
    have c1 : (X * (A * X)).trace = (A * (X * X)).trace := by
      rw [trace_mul_comm X (A * X),Matrix.mul_assoc]
    have c2 : (A * (X * (A * X))).trace = (X * (A * (X * A))).trace := by
      rw [trace_mul_comm A (X * (A * X))]
      simp only [Matrix.mul_assoc]
    rw [c1,c2,← Matrix.mul_assoc A X A]
    ring
  rw [lhs,← entry_trace p.close.1 X,thin_square_adj h p,abab]
  ring

theorem thin_frobenius_conservation (h : G.IsSRGWith 99 14 1 2) (p : Thin G X) :
    entryPair (O X) (O X) +
      (∑ i, ∑ j, if ¬ G.Adj i j then (A * X * A) i j * (A * X * A) i j else 0) =
      154 * entryPair X X + 3 * entryPair X (O X) := by
  have split : entryPair (A * X * A) (A * X * A) =
      entryPair (O X - X) (O X - X) +
        ∑ i, ∑ j, if ¬ G.Adj i j then (A * X * A) i j * (A * X * A) i j else 0 := by
    simp only [entryPair,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [ite_eq_right (not_not.mpr e),add_zero,thin_sandwich_edge p e,Matrix.sub_apply]
    · have oz : O X i j = 0 := by rw [← opposite_half,half_off _ e]
      rw [ite_eq_left e,Matrix.sub_apply,oz,thin_off_zero p e]
      ring
  have sub_exp : entryPair (O X - X) (O X - X) =
      entryPair (O X) (O X) - 2 * entryPair X (O X) + entryPair X X := by
    rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (O X) X]
    ring
  linarith only [thin_sandwich_energy h p,split,sub_exp]

def thinGap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  (11 : ℚ) • thinProjection G + thinProjection G ∘ₗ opposite G ∘ₗ thinProjection G

theorem thin_gap_nonneg (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    0 ≤ entryPair X (thinGap G X) := by
  let B := Θ X
  have p : Thin G B := thin_mem h X
  have cons := thin_frobenius_conservation h p
  have nn : (0 : ℚ) ≤ ∑ i, ∑ j,
      if ¬ G.Adj i j then (A * B * A) i j * (A * B * A) i j else (0 : ℚ) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by
      by_cases e : G.Adj i j
      · rw [ite_eq_right (not_not.mpr e)]
      · rw [ite_eq_left e]
        exact mul_self_nonneg _
  have sq_nn := entry_nonneg ((11 : ℚ) • B + O B)
  rw [entry_add,entry_add_right,entry_add_right,entry_smul,entry_smul_right,entry_smul,
    entry_smul_right,entry_comm (O B) B] at sq_nn
  have self_adj : entryPair X (thinGap G X) = 11 * entryPair B B + entryPair B (O B) := by
    have th_sym (U W : Matrix V V ℚ) : entryPair (Θ U) W = entryPair U (Θ W) := by
      rw [dual_pair,thin_dual]
    change entryPair X ((11 : ℚ) • Θ X + Θ (O (Θ X))) = _
    rw [entry_add_right,entry_smul_right,← th_sym X (O (Θ X))]
    have e1 : entryPair X (Θ X) = entryPair B B := by
      dsimp only [B]
      conv_lhs => rw [← LinearMap.congr_fun (thin_twice h) X,LinearMap.comp_apply,← th_sym]
    rw [e1]
  rw [self_adj]
  linarith only [cons,nn,sq_nn]

theorem thin_gap_kernel (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range Θ ⊓ LinearMap.ker (thinGap G) = edgeKernel G := by
  refine le_antisymm ?_ ?_
  · intro B hB
    rcases hB with ⟨hB_range,hk⟩
    have p : Thin G B := by
      obtain ⟨W,hW⟩ := hB_range
      rw [← hW]
      exact thin_mem h W
    have id_b : Θ B = B := thin_fixed h p
    have gk : thinGap G B = 0 := LinearMap.mem_ker.mp hk
    rw [thinGap,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      id_b] at gk
    have ob_proj : Θ (O B) = (-11 : ℚ) • B := by
      calc
        Θ (O B) = ((11 : ℚ) • B + Θ (O B)) - (11 : ℚ) • B := by abel
        _ = 0 - (11 : ℚ) • B := by rw [gk]
        _ = (-11 : ℚ) • B := by module
    have pair_b : entryPair B (O B) = -11 * entryPair B B := by
      conv_lhs => rw [← id_b,dual_pair,thin_dual,id_b,ob_proj,entry_smul_right]
    have sh := projection_shrinks (thin_twice h) thin_dual (O B)
    have proj_norm : entryPair (Θ (O B)) (Θ (O B)) = 121 * entryPair B B := by
      rw [ob_proj,entry_smul,entry_smul_right]
      ring
    have cons := thin_frobenius_conservation h p
    rw [pair_b] at cons
    rw [proj_norm] at sh
    have nn_term (i j : V) :
        0 ≤ if ¬ G.Adj i j then (A * B * A) i j * (A * B * A) i j else (0 : ℚ) := by
      by_cases e : G.Adj i j
      · rw [ite_eq_right (not_not.mpr e)]
      · rw [ite_eq_left e]
        exact mul_self_nonneg _
    have nn_sum : 0 ≤ ∑ i, ∑ j,
        if ¬ G.Adj i j then (A * B * A) i j * (A * B * A) i j else (0 : ℚ) :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => nn_term i j
    have zero_nonedge :
        (∑ i, ∑ j, if ¬ G.Adj i j then (A * B * A) i j * (A * B * A) i j else 0) = 0 := by
      linarith only [cons,sh,nn_sum]
    have ob_norm : entryPair (O B) (O B) = 121 * entryPair B B := by
      linarith only [cons,zero_nonedge]
    have diff_zero : entryPair (O B - Θ (O B)) (O B - Θ (O B)) = 0 := by
      have orth : entryPair (Θ (O B)) (O B) = entryPair (Θ (O B)) (Θ (O B)) := by
        conv_lhs => rw [← LinearMap.congr_fun (thin_twice h) (O B),LinearMap.comp_apply,dual_pair,
          thin_dual]
      rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (O B) (Θ (O B)),orth,ob_norm,
        proj_norm]
      ring
    have ob_eq : O B = (-11 : ℚ) • B := by
      rw [sub_eq_zero.mp (entry_zero diff_zero),ob_proj]
    have aba_eq : A * B * A = (-12 : ℚ) • B := by
      ext i j
      by_cases e : G.Adj i j
      · rw [thin_sandwich_edge p e,ob_eq,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
          smul_eq_mul]
        ring
      · have row_z := (sum_eq_zero_iff_of_nonneg fun k _ =>
          sum_nonneg fun l _ => nn_term k l).mp zero_nonedge i (mem_univ _)
        have ij_z := (sum_eq_zero_iff_of_nonneg fun l _ => nn_term i l).mp row_z j (mem_univ _)
        rw [ite_eq_left e] at ij_z
        rw [mul_self_eq_zero.mp ij_z,Matrix.smul_apply,thin_off_zero p e,smul_zero]
    have xj : B * J = 0 := by
      ext i j
      rw [loads_ones,thin_zero_loads p,Pi.zero_apply,Matrix.zero_apply]
    have jx : J * B = 0 := by
      have t := congrArg transpose xj
      rwa [transpose_mul,onesMatrix_transpose,p.close.1.eq,transpose_zero] at t
    have lb_zero : entryPair (L B) (L B) = 0 := by
      rw [entry_trace (shift_symm (G := G) p.close.1),shift_apply]
      have expand_l : ((A * B + B * A + B) * (A * B + B * A + B)).trace =
          2 * ((A * A) * (B * B)).trace + 2 * (B * (A * B * A)).trace +
            4 * (A * (B * B)).trace + (B * B).trace := by
        simp only [Matrix.add_mul,Matrix.mul_add,trace_add,Matrix.mul_assoc]
        have t1 : (A * (B * (A * B))).trace = (B * (A * B * A)).trace := by
          rw [trace_mul_comm A (B * (A * B))]
          simp only [Matrix.mul_assoc]
        have t2 : (A * (B * (B * A))).trace = ((A * A) * (B * B)).trace := by
          have a2 : A * (B * (B * A)) = (A * (B * B)) * A := by simp only [Matrix.mul_assoc]
          rw [a2,trace_mul_comm (A * (B * B)) A]
          simp only [Matrix.mul_assoc]
        have t3 : (B * (A * (A * B))).trace = ((A * A) * (B * B)).trace := by
          rw [trace_mul_comm B (A * (A * B))]
          simp only [Matrix.mul_assoc]
        have t4 : (B * (A * (B * A))).trace = (B * (A * B * A)).trace := by
          simp only [Matrix.mul_assoc]
        have t5 : (B * (B * A)).trace = (A * (B * B)).trace := by
          rw [← Matrix.mul_assoc B B A,trace_mul_comm (B * B) A]
        have t6 : (B * (A * B)).trace = (A * (B * B)).trace := by
          rw [trace_mul_comm B (A * B)]
          simp only [Matrix.mul_assoc]
        rw [t1,t2,t3,t4,t5,t6]
        simp only [Matrix.mul_assoc]
        ring
      rw [expand_l,adjMatrix_sq_rat h,aba_eq]
      have jbb : J * (B * B) = 0 := by rw [← Matrix.mul_assoc,jx,Matrix.zero_mul]
      simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
        jbb,smul_zero,add_zero,trace_sub,trace_smul,smul_eq_mul,← entry_trace p.close.1 B,
        thin_square_adj h p]
      ring
    exact ⟨p.close,LinearMap.mem_ker.mpr (entry_zero lb_zero)⟩
  · rintro X p
    have th : Thin G X := kernel_thin h p
    have id_x : Θ X = X := thin_fixed h th
    refine ⟨⟨X,id_x⟩,LinearMap.mem_ker.mpr ?_⟩
    have aba : A * X * A = (-12 : ℚ) • X := shift_sandwich_zero h p.2
    have ox : O X = (-11 : ℚ) • X := by
      ext i j
      by_cases e : G.Adj i j
      · have ed := thin_sandwich_edge th e
        rw [aba,Matrix.smul_apply,smul_eq_mul] at ed
        rw [Matrix.smul_apply,smul_eq_mul]
        linarith only [ed]
      · rw [← opposite_half,half_off _ e,Matrix.smul_apply,thin_off_zero th e,smul_zero]
    rw [thinGap,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      id_x,ox,map_smul,id_x]
    module

theorem thin_gap_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (thinGap G)) + Module.finrank ℚ (edgeKernel G) = 364 := by
  have proj_th : LinearMap.IsProj (LinearMap.range Θ) Θ := by
    refine ⟨LinearMap.mem_range_self Θ,?_⟩
    intro _ hx
    obtain ⟨Y,rfl⟩ := hx
    exact LinearMap.congr_fun (thin_twice h) Y
  have dim_th : Module.finrank ℚ (LinearMap.range Θ) = 364 := by
    have t := proj_th.trace
    rw [thin_trace h] at t
    exact_mod_cast t.symm
  have map_eq : (LinearMap.range Θ).map (thinGap G) = LinearMap.range (thinGap G) := by
    refine le_antisymm (fun _ ⟨X,_,hX⟩ => ⟨X,hX⟩) ?_
    rintro _ ⟨X,rfl⟩
    refine ⟨Θ X,LinearMap.mem_range_self Θ X,?_⟩
    have t := LinearMap.congr_fun (thin_twice h) X
    rw [LinearMap.comp_apply] at t
    simp only [thinGap,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,t]
  have rk := restrict_rank (LinearMap.range Θ) (thinGap G)
  rwa [map_eq,thin_gap_kernel h,dim_th] at rk

theorem thin_gap_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (thinGap G) = 3976 - 4 / 99 * ((prismPairs G).card : ℚ) := by
  have cyc : tr (Θ ∘ₗ O ∘ₗ Θ) = tr (Θ ∘ₗ O) := by
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',← LinearMap.comp_assoc,thin_twice h]
  rw [thinGap,map_add,map_smul,cyc,thin_trace h,thin_opposite_prisms h,smul_eq_mul]
  ring

def mobiusMass (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ∑ a : G.Dart, ∑ b : G.Dart, twoSteps G a b * twoSteps G a b.symm

lemma mobius_nonneg (h : G.IsSRGWith 99 14 1 2) : 0 ≤ mobiusMass G :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (steps_entries h a b).1 (steps_entries h a b.symm).1

lemma untwisted_capacity (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0) :
    twoSteps G a b + (1 / 2 : ℚ) * tipLoad h a b ≤
      2 + (1 / 2 : ℚ) * once a b + (1 / 2 : ℚ) * allStarts h a b -
        firstContact a b - firstContact a.symm b.symm := by
  have v := once_nonneg a b
  have u := add_nonneg (once_nonneg (turn h a) b) (once_nonneg (turn h (turn h a)) b)
  have f (i j : V) : A i j ≤ 1 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    split <;> norm_num
  have z : tipLoad h a b ≤ 2 := (add_le_add (f _ _) (f _ _)).trans (by norm_num)
  change _ ≤ 2 + (1 / 2 : ℚ) * once a b + (1 / 2 : ℚ) * allStarts h a b -
    A a.fst b.fst - A a.snd b.snd
  rw [allStarts,_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.adjMatrix_apply]
  by_cases i : G.Adj a.fst b.fst
  · have s := start_load h n (.inl i)
    have t : twoSteps G a b ≤ 1 := near_bound h i
    rw [ite_eq_left i]
    by_cases j : G.Adj a.snd b.snd
    · rw [ite_eq_left j]
      linarith only [s,t,once_parallel h (contact_square h n i j)]
    · rw [ite_eq_right j]
      linarith only [s,t,v]
  · rw [ite_eq_right i]
    by_cases j : G.Adj a.snd b.snd
    · have s := start_load h n (.inr j)
      have t : twoSteps G a b ≤ 1 := by
        rw [← two_reverse]
        exact near_bound h j
      rw [ite_eq_left j]
      linarith only [s,t,v]
    · rw [ite_eq_right j]
      by_cases k : G.Adj (tip h a) b.fst ∨ G.Adj (tip h a) b.snd
      · have t : twoSteps G a b ≤ 1 := by
          rcases k with k1|k2
          · exact tip_one h k1
          · rw [← two_reverse]
            exact tip_one h (by rwa [tip_flip])
        linarith only [t,z,v,u]
      · push Not at k
        have e : tipLoad h a b = 0 := by simp [tipLoad,k.1,k.2]
        have l : twoSteps G a b ≤ 2 := (steps_entries h a b).2
        linarith only [e,l,v,u]

lemma untwisted_energy_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twoSteps G a b * twoSteps G a b) + (1 / 4 : ℚ) * (∑ b, twice a b * tipLoad h a b) ≤
      240 + (1 / 4 : ℚ) * (∑ b, twice a b * once a b) +
        (1 / 4 : ℚ) * (∑ b, twice a b * allStarts h a b) := by
  have v (b : G.Dart) :
      twoSteps G a b * twoSteps G a b + (1 / 2 : ℚ) * (twoSteps G a b * tipLoad h a b) ≤
        2 * twoSteps G a b + (1 / 2 : ℚ) * (twoSteps G a b * once a b) +
          (1 / 2 : ℚ) * (twoSteps G a b * allStarts h a b) -
          twoSteps G a b * firstContact a b - twoSteps G a b * firstContact a.symm b.symm := by
    by_cases n : twoSteps G a b = 0
    · simp [n]
    · linarith only [mul_le_mul_of_nonneg_left (untwisted_capacity h n) (steps_entries h a b).1]
  have t := sum_le_sum (s := univ) fun b _ => v b
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,steps_sum h,two_first h,two_second h] at t
  have f (b : G.Dart) : tipLoad h a b.symm = tipLoad h a b := add_comm _ _
  have d1 := twice_dots a (tipLoad h a) f
  have d2 := twice_dots a (once a) (once_flip a)
  have d3 := twice_dots a (allStarts h a) (all_starts_flip h a)
  linarith only [t,d1,d2,d3]

theorem untwisted_steps_energy (h : G.IsSRGWith 99 14 1 2) :
    (∑ a : G.Dart, ∑ b : G.Dart, twoSteps G a b * twoSteps G a b) ≤
      228 * 1386 + returnMass G + bendMass h / 4 := by
  have t := sum_le_sum (s := univ) fun a _ => untwisted_energy_row h a
  simp only [sum_add_distrib,sum_const,card_univ,dart_count h,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum] at t
  have m1 : (∑ a, ∑ b, twice a b * tipLoad h a b) = dartPair (twice (G := G)) (tipLoad h) := rfl
  have m2 : (∑ a, ∑ b, twice a b * once a b) = dartPair (twice (G := G)) once := rfl
  have m3 : (∑ a, ∑ b, twice a b * allStarts h a b) = dartPair (twice (G := G)) (allStarts h) := rfl
  rw [m1,m2,m3,third_mass h,start_twice h,dart_pair_comm twice once] at t
  unfold returnMass at *
  linarith

theorem fold_fourth_mobius (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E_d (P_d * (P_d * (P_d * P_d))) ≤
      515592 + returnMass G + bendMass h / 4 + mobiusMass G := by
  have split : dartPair (twice (G := G)) twice =
      2 * (∑ a : G.Dart, ∑ b : G.Dart, twoSteps G a b * twoSteps G a b) + 2 * mobiusMass G := by
    have sym_sum : (∑ a : G.Dart, ∑ b : G.Dart, twoSteps G a b.symm * twoSteps G a b.symm) =
        ∑ a : G.Dart, ∑ b : G.Dart, twoSteps G a b * twoSteps G a b :=
      sum_congr rfl fun a _ => reverse_sum (fun b => twoSteps G a b * twoSteps G a b)
    have cross_sum : (∑ a : G.Dart, ∑ b : G.Dart, twoSteps G a b.symm * twoSteps G a b) =
        mobiusMass G := by
      unfold mobiusMass
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
    unfold dartPair twice
    simp only [add_mul,mul_add,sum_add_distrib,sym_sum,cross_sum]
    unfold mobiusMass
    ring
  have e : dartPair (twice (G := G)) twice = dartPair (twoSteps G * E_d) (twoSteps G * E_d) := by
    simp only [dartPair,twice_matrix]
  have s : twoSteps G * twoSteps G =
      P_d * (P_d * (P_d * P_d)) - (24 : ℚ) • (P_d * P_d) + (144 : ℚ) • 1 := by
    simp only [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [e,pair_fold _ _ (by rw [steps_transpose,steps_flip]),steps_transpose,s,fold_add,fold_sub,
    fold_smul,fold_smul,fold_square h,fold_one h] at split
  linarith only [split,untwisted_steps_energy h]

theorem mobius_edge_gap (h : G.IsSRGWith 99 14 1 2) :
    23 * 4944^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) + 9520 * returnMass G ≤
      3901468032 + 7680 * mobiusMass G := by
  let D := edgeDual P_d (turnSum h)
  let C := edgeCore P_d (turnSum h)
  let S := starTest G
  let W := (12 : ℚ) • (1 : Matrix G.Dart G.Dart ℚ) - P_d
  have dc : Dᵀ = C := by
    simp only [D,C,edgeDual,edgeCore,transpose_add,transpose_sub,transpose_smul,transpose_mul,
      transpose_one,parallel_transpose,turn_transpose]
  have g : W * E_d = E_d * W := by
    dsimp only [W]
    rw [Matrix.sub_mul,Matrix.mul_sub,parallel_flip,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
  have t : (edgeTest h * E_d * W * (edgeTest h * E_d)ᵀ).trace =
      2 * foldTrace E_d ((D + S) * (W * (C + S))) := by
    rw [transpose_mul,flip_transpose,edgeTest,transpose_add,test_transpose]
    change ((D + S) * E_d * W * (E_d * (Dᵀ + S))).trace = _
    rw [dc,Matrix.mul_assoc (D + S),← g,Matrix.mul_assoc (D + S),Matrix.mul_assoc W,
      ← Matrix.mul_assoc E_d,flip_twice,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
      smul_eq_mul]
    congr 1
    have q0 : (C + S) * E_d = E_d * (C + S) := by
      have c {X Y : Matrix G.Dart G.Dart ℚ} (p : X * E_d = E_d * X) (q1 : Y * E_d = E_d * Y) :
          (X * Y) * E_d = E_d * (X * Y) := by
        rw [Matrix.mul_assoc,q1,← Matrix.mul_assoc,p,Matrix.mul_assoc]
      simp only [C,S,edgeCore,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,c parallel_flip parallel_flip,
        parallel_flip,c parallel_flip (turn_flip h),c (turn_flip h) parallel_flip,test_flip]
    rw [foldTrace,Matrix.mul_assoc,Matrix.mul_assoc,q0]
  have s : foldTrace E_d (S * (W * C)) = foldTrace E_d (D * (W * S)) := by
    rw [← fold_transpose,transpose_mul,transpose_mul,gap_transpose,test_transpose,← dc,
      transpose_transpose,Matrix.mul_assoc]
  have m := core_words (parallel_flip (G := G)) (turn_flip h) (turn_square h)
  change foldTrace E_d (D * (W * C)) = _ at m
  have u := star_total_trace h
  change 2 * foldTrace E_d (D * (W * S)) + foldTrace E_d (S * (W * S)) = _ at u
  have mult : 23 * 4944^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤
      (edgeTest h * E_d * W * (edgeTest h * E_d)ᵀ).trace := by
    refine weighted_multiplicity (edgeTest h * E_d) W 4944 23 gap_transpose (gap_nonneg h)
      ((onDarts G).domRestrict (edgeKernel G)) (edge_injection h)
      (fun w => test_action h w.property) ?_
    intro w
    change W *ᵥ onDarts G w.val = _
    dsimp only [W]
    rw [sub_mulVec,smul_mulVec,one_mulVec,edge_action h w.property]
    change _ = (23 : ℚ) • onDarts G w.val
    module
  rw [t,Matrix.add_mul,Matrix.mul_add W,Matrix.mul_add D,Matrix.mul_add S,fold_add,fold_add,
    fold_add,s,m,fold_one h,fold_parallel h,fold_turned h,fold_square h,fold_square_turned h,
    fold_cube h,fold_cube_turned h,fold_turned_square h] at mult
  linarith only [mult,u,fold_fourth_mobius h,fold_fifth h,fourth_turned_nonneg h,
    split_turned_nonneg h,turn_budget h]

theorem square_lower_of_mobius_nine (h : G.IsSRGWith 99 14 1 2)
    (hm : mobiusMass G ≤ 161 * 1386) :
    Module.finrank ℚ (edgeKernel G) ≤ 9 ∧ 289 ≤ Module.finrank ℚ (squareSpace G) := by
  have k : Module.finrank ℚ (edgeKernel G) ≤ 9 := by
    by_contra! p
    have q1 : (10 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
    linarith only [q1,mobius_edge_gap h,hm,return_nonneg G h]
  have d := dimension_sum h
  exact ⟨k,by omega⟩

theorem square_lower_of_mobius_eight (h : G.IsSRGWith 99 14 1 2)
    (hm : mobiusMass G ≤ 108 * 1386) :
    Module.finrank ℚ (edgeKernel G) ≤ 8 ∧ 290 ≤ Module.finrank ℚ (squareSpace G) := by
  have k : Module.finrank ℚ (edgeKernel G) ≤ 8 := by
    by_contra! p
    have q1 : (9 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
    linarith only [q1,mobius_edge_gap h,hm,return_nonneg G h]
  have d := dimension_sum h
  exact ⟨k,by omega⟩

theorem square_lower_of_mobius_seven (h : G.IsSRGWith 99 14 1 2)
    (hm : mobiusMass G ≤ 55 * 1386) :
    Module.finrank ℚ (edgeKernel G) ≤ 7 ∧ 291 ≤ Module.finrank ℚ (squareSpace G) := by
  have k : Module.finrank ℚ (edgeKernel G) ≤ 7 := by
    by_contra! p
    have q1 : (8 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
    linarith only [q1,mobius_edge_gap h,hm,return_nonneg G h]
  have d := dimension_sum h
  exact ⟨k,by omega⟩

theorem square_lower_of_mobius_six (h : G.IsSRGWith 99 14 1 2)
    (hm : mobiusMass G ≤ 3 * 1386) :
    Module.finrank ℚ (edgeKernel G) ≤ 6 ∧ 292 ≤ Module.finrank ℚ (squareSpace G) := by
  have k : Module.finrank ℚ (edgeKernel G) ≤ 6 := by
    by_contra! p
    have q1 : (7 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
    linarith only [q1,mobius_edge_gap h,hm,return_nonneg G h]
  have d := dimension_sum h
  exact ⟨k,by omega⟩

end Conway99.Correspondence
