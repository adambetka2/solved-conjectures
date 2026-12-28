module

public import Conway99.PrismRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.PrismRank

open Finset Rigidity Diagonal Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x : V}

def distant (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) : Prop :=
  x ∉ T ∧ hit G T x = 0

def keep (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (L : Lines G) : Prop :=
  ∃ x ∈ L.val, distant G T x

lemma few_near (h : G.IsSRGWith 99 14 1 2) (nx : x ∉ T) :
    ∑ y ∈ G.neighborFinset x, (mark T y + hit G T y) = 2 * T.card := by
  rw [sum_add_distrib,show ∑ y ∈ G.neighborFinset x, mark T y = hit G T x by
    simp only [mark,sum_boole,hit_eq,filter_mem_eq_inter,inter_comm]]
  have k := moment h {x} T
  rw [show ({x} : Finset V) ∩ T = ∅ by ext; simp; grind,card_empty,card_singleton,
    mass,sum_singleton] at k
  have E : ∑ y, hit G {x} y * hit G T y = ∑ y ∈ G.neighborFinset x, hit G T y := by
    rw [show G.neighborFinset x = univ.filter (G.Adj x) by ext; simp,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rw [hit,sum_singleton,Rigidity.symm]
    simp [edge]
  rw [E] at k
  omega

lemma escape (h : G.IsSRGWith 99 14 1 2) (c : T.card ≤ 3) (nx : x ∉ T) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ distant G T y ∧ distant G T z := by
  classical
  let N := G.neighborFinset x
  let D := N.filter (distant G T)
  let C := N.filter fun y => ¬ distant G T y
  have b : (C.card : ℤ) ≤ 2 * T.card := by
    rw [← few_near h nx]
    unfold C N
    rw [← sum_boole]
    refine sum_le_sum fun y _ => ?_
    have := hit_nonneg (G := G) T y
    unfold distant mark
    by_cases t : y ∈ T <;> simp [t] <;> omega
  have size : D.card + C.card = 14 := by
    rw [show D.card + C.card = N.card from card_filter_add_card_filter_not _]
    exact (SimpleGraph.card_neighborFinset_eq_degree _ _).trans (h.regular x)
  by_contra! no
  have f : ∀ y : D, ∃ z : C, G.Adj y.val z.val := by
    intro y
    obtain ⟨m,d⟩ := mem_filter.mp y.property
    have xy := (G.mem_neighborFinset x _).mp m
    obtain ⟨z,xz,yz⟩ := Diagonal.triangle h xy
    exact ⟨⟨z,mem_filter.mpr ⟨(G.mem_neighborFinset x _).mpr xz,no _ _ xy xz yz d⟩⟩,yz⟩
  choose g e using f
  have inj : Function.Injective g := by
    intro y z eq
    have p := e y
    rw [eq] at p
    have t := (G.mem_neighborFinset x _).mp (mem_filter.mp (g z).property).1
    exact Subtype.ext (unique h t ((G.mem_neighborFinset x _).mp (mem_filter.mp y.property).1)
      p.symm ((G.mem_neighborFinset x _).mp (mem_filter.mp z.property).1) (e z).symm)
  have := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_coe] at this
  omega

lemma vanish (h : G.IsSRGWith 99 14 1 2) (c : T.card ≤ 3) {v : V → ZMod 7}
    (eig : (incidence G)ᵀ *ᵥ (incidence G *ᵥ v) = (3 : ZMod 7) • v)
    (zero : ∀ L : Lines G, keep G T L → (incidence G *ᵥ v) L = 0) : v = 0 := by
  have farZero (y : V) (dy : distant G T y) : v y = 0 := by
    have e := congrFun eig y
    rw [Pi.smul_apply,smul_eq_mul] at e
    apply (mul_eq_zero.mp (e.symm.trans _)).resolve_left (by decide)
    change (∑ L, (incidence G)ᵀ y L * (incidence G *ᵥ v) L) = 0
    refine sum_eq_zero fun L _ => ?_
    by_cases m : y ∈ L.val
    · rw [zero L ⟨y,m,dy⟩,mul_zero]
    · simp [incidence,m]
  have out (y : V) (m : y ∉ T) : v y = 0 := by
    obtain ⟨a,b,ya,yb,ab,fa,fb⟩ := escape h c m
    let L : Lines G := ⟨{y,a,b},SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨ya,yb,ab⟩)⟩
    have k := zero L ⟨a,by simp [L],fa⟩
    simp only [mulVec,dotProduct,incidence,of_apply,ite_mul,one_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter,L] at k
    simpa [sum_insert,ya.ne,yb.ne,ab.ne,farZero a fa,farZero b fb] using k
  funext y
  by_cases m : y ∈ T
  · obtain ⟨a,b,ya,yb,ab,fa,fb⟩ := escape h (T := T.erase y)
      ((card_erase_le).trans c) (notMem_erase _ _)
    have av := out a (fun ma => fa.1 (mem_erase.mpr ⟨ya.ne.symm,ma⟩))
    rw [mulVec_mulVec] at eig
    have e := congrFun eig a
    simp only [mulVec,dotProduct,incidence_product h,Pi.smul_apply,smul_eq_mul,av,mul_zero] at e
    rw [sum_eq_single y] at e
    · simpa [edge,ya.symm] using e
    · intro z _ n
      by_cases zt : z ∈ T
      · have na : ¬ G.Adj a z := fun az => by
          have b := hit_pos.mpr (show ∃ r ∈ T.erase y, G.Adj a r from
            ⟨z,mem_erase.mpr ⟨n,zt⟩,az⟩)
          exact (ne_of_gt b) fa.2
        simp [edge,na]
      · rw [out z zt,mul_zero]
    · simp
  · exact out y m

open scoped Classical

abbrev Exterior (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  {L : Lines G // keep G T L}

def rows (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    Matrix (Exterior G T) V (ZMod 7) := (incidence G).submatrix Subtype.val id

lemma retain_rank (h : G.IsSRGWith 99 14 1 2) (c : T.card ≤ 3) {ι : Type*} [Fintype ι]
    (X : Matrix V ι (ZMod 7)) :
    (rows G T * (seidel G * X)).rank = (seidel G * X).rank := by
  let A := seidel G * X
  let C := rows G T
  have E : LinearMap.ker (C * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext w
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,← mulVec_mulVec]
    constructor
    · intro z
      apply vanish h c
      · rw [mulVec_mulVec,mulVec_mulVec,show A = seidel G * X from rfl,
          ← Matrix.mul_assoc,scaled h,smul_mul,smul_mulVec]
      · intro L k
        exact congrFun z ⟨L,k⟩
    · intro z
      rw [z,mulVec_zero]
  have p := (C * A).mulVecLin.finrank_range_add_finrank_ker
  have q := A.mulVecLin.finrank_range_add_finrank_ker
  rw [E,finrank_range_mulVecLin] at p
  rw [finrank_range_mulVecLin] at q
  exact Nat.add_right_cancel (p.trans q.symm)

theorem exterior_rank (h : G.IsSRGWith 99 14 1 2) (c : T.card ≤ 3) :
    ((gram G).submatrix (fun L : Exterior G T => L.val) (fun L : Exterior G T => L.val)).rank =
      (seidel G).rank := by
  have p := retain_rank h c (1 : Matrix V V (ZMod 7))
  rw [Matrix.mul_one] at p
  have q := retain_rank h c (rows G T)ᵀ
  rw [← rank_transpose (seidel G * _),transpose_mul,transpose_transpose,seidel_symm,p] at q
  rw [gram,Matrix.mul_assoc]
  exact q

end Conway99.PrismRank
