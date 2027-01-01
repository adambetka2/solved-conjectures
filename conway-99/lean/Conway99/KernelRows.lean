module

public import Conway99.WedgeRelations
public import Conway99.KernelLoad
public import Conway99.SignedDegrees
public import Conway99.TightSets

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {Z S : Finset V}

local notation "A" => G.adjMatrix ℚ

lemma empty_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (z : ∀ x ∈ Z, ∀ y, X x y = 0) {a b : G.Dart} (q : (parallel G).Adj a b) :
    (marker Z b.fst + marker Z b.snd) * X a.fst a.snd ^ 2 +
      (marker Z a.fst + marker Z a.snd) * X b.fst b.snd ^ 2 ≤
        (X a.fst a.snd + X b.fst b.snd) ^ 2 := by
  have s : X.IsSymm := p.1.1
  have t := shift_square h p.1 (square_iff.mp q)
  rw [show shift G X = 0 from p.2,Matrix.zero_apply] at t
  have w (x y : V) (m : y ∈ Z) : X x y = 0 := by rw [s.apply y x]; exact z y m x
  have u (x y : V) (e : X x y ≠ 0) : marker Z x = 0 ∧ marker Z y = 0 := by
    constructor <;> refine ite_eq_right fun m => e ?_
    · exact z x m y
    · exact w x y m
  have r (x y : V) : marker Z x + marker Z y ≤ 1 ∨ x ∈ Z ∧ y ∈ Z := by
    unfold marker
    by_cases i : x ∈ Z <;> by_cases j : y ∈ Z <;> simp [i,j]
  have o (x y i j : V) (e : X x y = 0) (f : x ∈ Z ∧ y ∈ Z → X i j = 0) :
      (marker Z x + marker Z y) * X i j ^ 2 ≤ X i j ^ 2 := by
    rcases r x y with c|c
    · exact mul_le_of_le_one_left (sq_nonneg _) c
    · rw [f c]; norm_num
  by_cases i : X a.fst a.snd = 0
  · by_cases j : X b.fst b.snd = 0
    · rw [i,j]; norm_num
    rw [(u _ _ j).1,(u _ _ j).2,i,zero_add]
    linarith [o a.fst a.snd b.fst b.snd i fun m => by
      rw [i,z _ m.2,w _ _ m.1] at t
      rw [s.apply b.snd b.fst]
      linarith]
  by_cases j : X b.fst b.snd = 0
  · rw [(u _ _ i).1,(u _ _ i).2,j,add_zero]
    linarith [o b.fst b.snd a.fst a.snd j fun m => by
      rw [z _ m.1,w _ _ m.2,z _ m.2] at t
      linarith]
  rw [(u _ _ i).1,(u _ _ i).2,(u _ _ j).1,(u _ _ j).2]
  linarith [sq_nonneg (X a.fst a.snd + X b.fst b.snd)]

lemma empty_exterior (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (z : ∀ x ∈ Z, ∀ y, X x y = 0) {x y t : V} (e : G.Adj x y) (i : G.Adj x t) (j : G.Adj y t) :
    (∑ u ∈ exterior G x y t, marker Z u) * X x y ^ 2 =
      (∑ u ∈ G.neighborFinset x, marker Z u) * X x y ^ 2 := by
  have s : X.IsSymm := p.1.1
  by_cases n : X x y = 0
  · rw [n]; norm_num
  have a : marker Z y = 0 := ite_eq_right fun m => n (by rw [s.apply y x]; exact z y m x)
  have b : marker Z t = 0 := ite_eq_right fun m => n (by
    have r := edge_triangle h p e i j
    rw [z t m x,s.apply t y,z t m y] at r
    linarith)
  have m : y ∈ G.neighborFinset x := by simpa using e
  have k : t ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨j.ne.symm, by simpa using i⟩
  have r : ∑ u ∈ exterior G x y t, marker Z u = ∑ u ∈ G.neighborFinset x, marker Z u := by
    unfold exterior
    linarith [sum_erase_add _ (marker Z) m,sum_erase_add _ (marker Z) k]
  rw [r]

theorem empty_neighbors (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (z : ∀ x ∈ Z, ∀ y, X x y = 0) :
    2 * ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, load X y ≤ ∑ y, load X y := by
  let n (x : V) : ℚ := ∑ u ∈ G.neighborFinset x, marker Z u
  have s : X.IsSymm := p.1.1
  have d (f : V → ℚ) : (∑ a : G.Dart, f a.fst * X a.fst a.snd ^ 2) = ∑ x, f x * load X x := by
    rw [dart_totals G fun x y => f x * X x y ^ 2]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum,load]
    congr 1
    refine sum_subset (subset_univ _) fun y _ m => ?_
    rw [kernel_off h p fun e => m (by simpa using e),zero_pow two_ne_zero]
  have e : (∑ a : G.Dart, n a.snd * X a.fst a.snd ^ 2) = ∑ x, n x * load X x := by
    rw [← d,← Equiv.sum_comp (Function.Involutive.toPerm (fun a : G.Dart => a.symm)
      fun a => a.symm_symm)]
    exact sum_congr rfl fun a _ => by
      change n a.fst * X a.snd a.fst ^ 2 = _
      rw [s.apply]
  have t : (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a,
      (marker Z b.fst + marker Z b.snd) * X a.fst a.snd ^ 2) = 2 * ∑ x, n x * load X x := by
    rw [two_mul]
    nth_rw 1 [← d]
    rw [← e,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨c,i,j⟩ := Diagonal.triangle h a.adj
    have r := empty_exterior h p z a.adj.symm j i
    rw [s.apply] at r
    rw [← sum_mul,sum_add_distrib,parallel_sum h i j,parallel_sum_snd h i j,add_mul,
      empty_exterior h p z a.adj i j,r]
  have r : (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a,
      (marker Z a.fst + marker Z a.snd) * X b.fst b.snd ^ 2) = 2 * ∑ x, n x * load X x := by
    rw [← t,sum_comm' (t' := univ) (s' := fun b => (parallel G).neighborFinset b)
      (by intro a b; simp [_root_.SimpleGraph.adj_comm])]
  have f := parallel_energy h p
  have g : (∑ a : G.Dart, X a.fst a.snd ^ 2) = ∑ x, load X x := by
    simpa using d fun _ => 1
  have k : (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a,
      (marker Z b.fst + marker Z b.snd) * X a.fst a.snd ^ 2) +
      (∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a,
        (marker Z a.fst + marker Z a.snd) * X b.fst b.snd ^ 2) ≤
      ∑ a : G.Dart, ∑ b ∈ (parallel G).neighborFinset a, (X a.fst a.snd + X b.fst b.snd) ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun b m => empty_pair h p z ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  have m : ∑ x, n x * load X x = ∑ x ∈ Z, ∑ y ∈ G.neighborFinset x, load X y := by
    simp only [n,sum_mul]
    rw [sum_comm' (t' := univ) (s' := fun u => G.neighborFinset u)
      (by intro a b; simp [_root_.SimpleGraph.adj_comm])]
    simp only [marker,ite_mul,one_mul,zero_mul]
    rw [← sum_subset (subset_univ Z) fun x _ n => sum_eq_zero fun y _ => ite_eq_right n]
    exact sum_congr rfl fun x n => sum_congr rfl fun y _ => ite_eq_left n
  rw [t,r,f,g,m] at k
  linarith

lemma load_square (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    72 * ∑ x, load X x ^ 2 ≤ (∑ x, load X x) ^ 2 := by
  let d := load X
  have a := TriangleForest.dotProduct_self_nonneg (projF G *ᵥ d)
  have e : (projF G *ᵥ d) ⬝ᵥ (projF G *ᵥ d) = d ⬝ᵥ (projF G *ᵥ d) := by
    conv => rhs; rw [← projF_mul_self h,← mulVec_mulVec,dotProduct_mulVec,
      ← Matrix.mulVec_transpose,projF_transpose]
  have j : onesMatrix V *ᵥ d = fun _ => ∑ x, d x := by
    funext x; simp [mulVec,dotProduct,onesMatrix]
  have o : d ⬝ᵥ (fun _ => ∑ x, d x) = (∑ x, d x) ^ 2 := by
    simp only [dotProduct,← sum_mul,sq]
  have q : d ⬝ᵥ d = ∑ x, d x ^ 2 := sum_congr rfl fun x _ => (sq (d x)).symm
  have b : 11 * ∑ x, d x ^ 2 ≤ d ⬝ᵥ (A *ᵥ d) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    have t := mul_le_mul_of_nonneg_left (kernel_load h p x)
      (show 0 ≤ d x from sum_nonneg fun y _ => sq_nonneg _)
    change 11 * d x ^ 2 ≤ d x * ∑ y ∈ G.neighborFinset x, d y
    linarith [show d x * (11 * d x) = 11 * d x ^ 2 by ring]
  rw [e,projF,smul_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,j,
    dotProduct_smul,dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,o,q] at a
  simp only [smul_eq_mul] at a
  change 72 * ∑ x, d x ^ 2 ≤ (∑ x, d x) ^ 2
  linarith

lemma marker_square (h : G.IsSRGWith 99 14 1 2) (Z : Finset V) :
    ∑ x, ((A *ᵥ marker Z) x + 1/2 * marker Z x) ^ 2 = 49/4 * #Z + 2 * (#Z : ℚ) ^ 2 := by
  let m := marker Z
  have c : ∑ x, m x = #Z := by simp [m,marker]
  have q : m ⬝ᵥ m = #Z := by
    rw [← c]
    exact sum_congr rfl fun x _ => by by_cases i : x ∈ Z <;> simp [m,marker,i]
  have j : m ⬝ᵥ (onesMatrix V *ᵥ m) = (#Z : ℚ) ^ 2 := by
    have o : onesMatrix V *ᵥ m = fun _ => (#Z : ℚ) := by
      funext x; simp [mulVec,dotProduct,onesMatrix,c]
    rw [o,← c]
    simp only [dotProduct,← sum_mul,sq]
  have a : (A *ᵥ m) ⬝ᵥ (A *ᵥ m) = m ⬝ᵥ ((A * A) *ᵥ m) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← Matrix.mulVec_transpose,
      TriangleForest.adjMatrix_transpose,dotProduct_comm]
  have e : (∑ x, ((A *ᵥ m) x + 1/2 * m x) ^ 2) =
      (A *ᵥ m) ⬝ᵥ (A *ᵥ m) + m ⬝ᵥ (A *ᵥ m) + 1/4 * (m ⬝ᵥ m) := by
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  change (∑ x, ((A *ᵥ m) x + 1/2 * m x) ^ 2) = _
  rw [e,a,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,q,j]
  simp only [smul_eq_mul]
  ring

theorem eight_rows (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (c : 8 ≤ #Z)
    (z : ∀ x ∈ Z, ∀ y, X x y = 0) : X = 0 := by
  obtain ⟨W,w,n⟩ := exists_subset_card_eq c
  have zw : ∀ x ∈ W, ∀ y, X x y = 0 := fun x m => z x (w m)
  let d := load X
  let s := ∑ x, d x
  let m := marker W
  let y (x : V) : ℚ := (A *ᵥ m) x + 1/2 * m x
  have dn (x : V) : 0 ≤ d x := sum_nonneg fun y _ => sq_nonneg _
  have t := empty_neighbors h p zw
  have q := load_square h p
  have u : ∑ x, y x ^ 2 = 226 := by
    have r := marker_square h W
    rw [n] at r
    norm_num at r
    norm_num [y]
    exact r
  have k : ∑ x, m x = 8 := by simp [m,marker,n]
  have o : ∑ x, (A *ᵥ m) x = 112 := by
    have r : ∑ x, (A *ᵥ m) x = 14 * ∑ x, m x := by
      simp only [_root_.SimpleGraph.adjMatrix_mulVec_apply]
      rw [sum_comm' (t' := univ) (s' := fun u => G.neighborFinset u)
        (by intro a b; simp [_root_.SimpleGraph.adj_comm]),mul_sum]
      exact sum_congr rfl fun x _ => by
        rw [sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq x,
          nsmul_eq_mul]
        norm_num
    rw [r,k]; norm_num
  have v : ∑ x, y x = 116 := by
    simp only [y,sum_add_distrib,← mul_sum,o,k]; norm_num
  have g : ∑ x, d x * y x = ∑ x ∈ W, ∑ y ∈ G.neighborFinset x, d y := by
    have a (x : V) : d x * m x = 0 := by
      by_cases i : x ∈ W
      · have e : d x = 0 := sum_eq_zero fun y _ => by rw [zw x i y]; norm_num
        rw [e,zero_mul]
      · rw [show m x = 0 from ite_eq_right i,mul_zero]
    have b (x : V) : d x * y x = ∑ j ∈ G.neighborFinset x, m j * d x := by
      rw [← sum_mul,← _root_.SimpleGraph.adjMatrix_mulVec_apply]
      change d x * ((A *ᵥ m) x + 1/2 * m x) = _
      linarith [a x]
    simp only [b]
    rw [sum_comm' (t' := univ) (s' := fun u => G.neighborFinset u)
      (by intro a b; simp [_root_.SimpleGraph.adj_comm])]
    simp only [m,marker,ite_mul,one_mul,zero_mul]
    rw [← sum_subset (subset_univ W) fun x _ n => sum_eq_zero fun y _ => ite_eq_right n]
    exact sum_congr rfl fun x n => sum_congr rfl fun y _ => ite_eq_left n
  have f : 0 ≤ ∑ x, (d x - 125/6633 * s + s/134 * y x) ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have e : (∑ x, (d x - 125/6633 * s + s/134 * y x) ^ 2) =
      ∑ x, d x ^ 2 + 99 * (125/6633 * s) ^ 2 + (s/134) ^ 2 * ∑ x, y x ^ 2 -
        2 * (125/6633 * s) * s + 2 * (s/134) * ∑ x, d x * y x -
          2 * (125/6633 * s) * (s/134) * ∑ x, y x := by
    have r : (∑ _x : V, (125/6633 * s) ^ 2) = 99 * (125/6633 * s) ^ 2 := by
      rw [sum_const,card_univ,h.card,nsmul_eq_mul]; norm_num
    rw [← r]
    change _ = _ + _ + _ - 2 * (125/6633 * s) * (∑ x, d x) + _ - _
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have sn : 0 ≤ s := sum_nonneg fun x _ => dn x
  have l : s = 0 := by
    rw [e,u,v,g] at f
    have r := mul_le_mul_of_nonneg_left t sn
    change s * (2 * ∑ x ∈ W, ∑ y ∈ G.neighborFinset x, d y) ≤ s * s at r
    change 72 * ∑ x, d x ^ 2 ≤ s ^ 2 at q
    nlinarith
  ext i j
  have r := (sum_eq_zero_iff_of_nonneg fun x _ => dn x).mp l i (mem_univ _)
  have r' := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (X i x)).mp r j (mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.mp r'

theorem weight_vertices (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (n : X ≠ 0) :
    92 ≤ {x | ∃ y, X x y ≠ 0}.ncard := by
  classical
  have w : {x | ∃ y, X x y ≠ 0} = ((univ.filter fun x => ∃ y, X x y ≠ 0 : Finset V) : Set V) := by
    ext x; simp
  rw [w,Set.ncard_coe_finset]
  by_contra! c
  apply n
  refine eight_rows (Z := univ.filter fun x => ¬∃ y, X x y ≠ 0) h p ?_ fun x m y => ?_
  · have t := card_filter_add_card_filter_not (s := (univ : Finset V)) fun x => ∃ y, X x y ≠ 0
    rw [card_univ,h.card] at t
    omega
  · by_contra q
    exact (mem_filter.mp m).2 ⟨y,q⟩

theorem grid_rows (h : G.IsSRGWith 99 14 1 2) (g : S ∈ Diagonal.grids G) (p : X ∈ edgeKernel G)
    (i : ∀ x ∈ S, ∀ y ∈ S, X x y = 0) (o : X *ᵥ marker S = 0) : X = 0 := by
  have t := grid_tight h g
  have s : X.IsSymm := p.1.1
  have c : #S = 9 := (Diagonal.mem_grids.mp g).1
  refine eight_rows (Z := S) h p (by omega) fun x m y => ?_
  by_cases n : y ∈ S
  · exact i x m y n
  by_cases a : G.Adj y x
  · obtain ⟨u,e⟩ := card_eq_one.mp (t.outside y n)
    have r : x = u := mem_singleton.mp (e ▸ mem_inter.mpr ⟨by simpa using a,m⟩)
    have q := congrFun o y
    rw [mulVec,dotProduct,sum_eq_single x] at q
    · rwa [show marker S x = 1 from ite_eq_left m,mul_one,s.apply x y] at q
    · intro v _ w
      by_cases l : v ∈ S
      · rw [kernel_off h p fun b => w ?_,zero_mul]
        exact (mem_singleton.mp (e ▸ mem_inter.mpr ⟨by simpa using b,l⟩)).trans r.symm
      · rw [show marker S v = 0 from ite_eq_right l,mul_zero]
    · exact fun l => (l (mem_univ _)).elim
  · rw [s.apply y x]
    exact kernel_off h p a

end Conway99.Correspondence
