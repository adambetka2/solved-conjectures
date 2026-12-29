module

public import Conway99.PairExchange
public import Conway99.SquareReversal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

def OppositeSigns (G : _root_.SimpleGraph V) (W : Matrix V V ℤ) : Prop :=
  (∀ ⦃x y⦄, ¬ G.Adj x y → W x y = 0) ∧
  ∀ ⦃x u y v⦄, circuit G x u y v → W x u = - W v y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma OppositeSigns.transpose (p : OppositeSigns G W) : OppositeSigns G Wᵀ :=
  ⟨fun {_ _} n => p.1 (fun e => n e.symm),fun {_ _ _ _} c => p.2 c.rot.rev⟩

lemma OppositeSigns.across (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ u ∈ exterior G x y z, W x u) = - ∑ v ∈ exterior G y x z, W y v := by
  rw [← sum_neg_distrib]
  choose f hf uf using fun u (m : u ∈ exterior G x y z) => other_corner h e a b m
  choose g hg ug using fun v (m : v ∈ exterior G y x z) => other_corner h e.symm b a m
  refine sum_bij' f g (fun u m => (hf u m).1) (fun v m => (hg v m).1) ?_ ?_ ?_
  · intro u m
    exact (ug (f u m) (hf u m).1 u ⟨m,(hf u m).2.symm⟩).symm
  · intro v m
    exact (uf (g v m) (hg v m).1 v ⟨m,(hg v m).2.symm⟩).symm
  · intro u m
    obtain ⟨mv,uv⟩ := hf u m
    have l := m
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at l mv
    exact p.2 ⟨mv.2.1.symm,l.2.1,l.2.2,uv,mv.2.2.symm,e.symm⟩

lemma OppositeSigns.row (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    ∑ i ∈ G.neighborFinset x, W x i = W x y + W x z := by
  have r := p.across h e a b
  have s := p.across h b e.symm a.symm
  have t := p.across h a.symm b.symm e
  have rev (i j k : V) : exterior G i j k = exterior G i k j := by
    unfold exterior
    exact erase_right_comm
  rw [rev y z x] at s
  rw [rev z x y,rev x z y] at t
  have u : y ∈ G.neighborFinset x := by simpa using e
  have v : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  unfold exterior at r s t
  linarith [sum_erase_add _ (W x) u, sum_erase_add _ (W x) v]

lemma OppositeSigns.row_zero (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ i ∈ G.neighborFinset x, W x i = 0 := by
  have a : ∀ y ∈ G.neighborFinset x, ∃ z, G.Adj x z ∧ G.Adj y z ∧
      ∀ u, G.Adj x u → G.Adj y u → u = z :=
    fun y m => one_parent h (by simpa using m)
  choose f hf jf tf using a
  let d := ∑ i ∈ G.neighborFinset x, W x i
  have l : ∑ y ∈ G.neighborFinset x, (d - 2 * W x y) = 0 := by
    refine sum_involution f ?_ (fun y m _ => (jf y m).ne.symm)
      (fun y m => by simpa using hf y m) ?_
    · intro y m
      have e : G.Adj x y := by simpa using m
      rw [show d = _ from p.row h e (hf y m) (jf y m)]
      ring
    · intro y m
      symm
      exact tf _ _ y (by simpa using m) (jf y m).symm
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at l
  unfold d at l
  push_cast at l
  linarith

lemma OppositeSigns.field (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) :
    EdgeField G W := by
  refine ⟨p.1,?_⟩
  ext i j
  simp only [Matrix.mul_apply,constantMatrix,Matrix.of_apply,mul_one,Matrix.zero_apply]
  rw [← sum_filter_of_ne (p := G.Adj i) (fun k _ n => not_not.mp fun r => n (p.1 r)),
    show univ.filter (G.Adj i) = G.neighborFinset i by ext; simp]
  exact p.row_zero h i

lemma OppositeSigns.expand (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) :
    sphere G W = W * Matrix.of (edge G) + W := by
  have q : pairError G W = 0 := by
    ext i j
    by_cases e : G.Adj i j
    · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
      rw [(p.field h).error_side h e a b,add_comm,← p.row h e a b,p.row_zero h,Matrix.zero_apply]
    exact (p.field h).error_out e
  rw [pairError,inward] at q
  exact (sub_eq_zero.mp (by rw [add_sub_right_comm]; exact q :
    W * Matrix.of (edge G) + W - sphere G W = 0)).symm

lemma OppositeSigns.flip (p : OppositeSigns G W) (h : G.IsSRGWith 99 14 1 2) :
    sphere G Wᵀ = - (sphere G W)ᵀ := by
  ext i j
  by_cases e : G.Adj i j
  · simp [sphere,remote_edge _ e,remote_edge _ e.symm]
  by_cases n : j = i
  · subst j
    simp [sphere,remote_self]
  obtain ⟨u,v,d,b,a,f,c,_⟩ := two_parents h n (fun t => e t.symm)
  have w : circuit G j u i v := ⟨n,d,b,a.symm,c,f.symm⟩
  rw [Matrix.neg_apply,Matrix.transpose_apply,(p.field h).pair_read h w,
    (p.transpose.field h).pair_read h w.rot.rot,Matrix.transpose_apply,Matrix.transpose_apply,
    p.2 w,p.2 w.rev]
  ring

theorem opposite_zero (h : G.IsSRGWith 99 14 1 2) (p : OppositeSigns G W) : W = 0 := by
  let A := Matrix.of (edge G)
  let S := sphere G W
  have r : S = W * A + W := p.expand h
  have t := congrArg Matrix.transpose (p.transpose.expand h)
  rw [p.flip h,transpose_neg,transpose_transpose,transpose_add,transpose_mul,
    edge_transpose,transpose_transpose] at t
  change -S = A * W + W at t
  have u : S * A = (12 : ℤ) • W := by
    rw [r]
    exact centered_product h (p.field h).2
  have v := congrArg Matrix.transpose (centered_product h (p.transpose.field h).2)
  rw [← p.transpose.expand h,p.flip h,transpose_mul,edge_transpose,
    transpose_neg,transpose_transpose,transpose_smul,transpose_transpose] at v
  change A * -S = (12 : ℤ) • W at v
  have d : W * A = A * W := by
    have q : -S * A = A * S := by rw [Matrix.neg_mul,u,← v,Matrix.mul_neg,neg_neg]
    conv_lhs at q => rw [t,Matrix.add_mul,Matrix.mul_assoc]
    conv_rhs at q => rw [r,Matrix.mul_add]
    exact add_left_cancel q
  rw [← d,← r] at t
  have k : S = 0 := by
    ext i j
    have l := congrArg (fun M => M i j) t
    rw [Matrix.neg_apply] at l
    exact show S i j = 0 by omega
  rw [k,Matrix.zero_mul] at u
  ext i j
  have l := congrArg (fun M => M i j) u
  simp only [Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul] at l
  exact show W i j = 0 by omega

theorem skew_kernel (h : G.IsSRGWith 99 14 1 2) (s : Wᵀ = -W)
    (p : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0)
    (r : ∀ ⦃i j⦄, ¬ G.Adj i j →
        (Matrix.of (edge G) * W + W * Matrix.of (edge G)) i j = 0) : W = 0 := by
  have t : (W * Matrix.of (edge G))ᵀ = -(Matrix.of (edge G) * W) := by
    rw [transpose_mul,edge_transpose,s,Matrix.mul_neg]
  have k (i j : V) : W j i = - W i j := congrArg (fun M => M i j) s
  have q {i a j b : V} (c : circuit G i a j b) :
      W i a + W i b = W j b + W j a := by
    have d := r (c.missing h)
    have l := congrArg (fun M => M i j) t
    rw [Matrix.add_apply] at d
    rw [Matrix.transpose_apply,Matrix.neg_apply] at l
    have w : (W * Matrix.of (edge G)) i j = (W * Matrix.of (edge G)) j i := by omega
    rwa [edge_product p,edge_product p,c.parents h,c.rot.rot.parents h,
      sum_pair c.2.1,sum_pair c.2.1.symm] at w
  refine opposite_zero h ⟨p,fun {i a j b} c => ?_⟩
  have f := q c
  have g := q c.rot
  rw [k i a,k j a,k j b,k i b] at g
  rw [k j b]
  omega

end Conway99.Transport
