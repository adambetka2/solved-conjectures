module

public import Conway99.PairSites

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest Module

section Margins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hollow_margin_rank (n : Fintype.card ι = 12)
    (S : Submodule ℚ (Matrix ι ι ℚ))
    (p : ∀ X ∈ S, ∀ i, X i i = 0 ∧ ∑ j, X i j = 0 ∧ ∑ j, X j i = 0) :
    finrank ℚ S ≤ 109 := by
  obtain ⟨o⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let f : (S × (ι → ℚ) × (ι → ℚ) × (ι → ℚ)) →ₗ[ℚ] (Matrix ι ι ℚ × ℚ) :=
    { toFun := fun u => (Matrix.of fun i j =>
        u.1.val i j + u.2.1 i + u.2.2.1 j + if i = j then u.2.2.2 i else 0, u.2.1 o)
      map_add' := by
        intro u v
        refine Prod.ext ?_ rfl
        ext i j
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Matrix.add_apply,Pi.add_apply,of_apply]
        split <;> ring
      map_smul' := by
        intro c u
        refine Prod.ext ?_ rfl
        ext i j
        simp only [Prod.smul_fst,Prod.smul_snd,SetLike.val_smul,Matrix.smul_apply,Pi.smul_apply,
          Rat.smul_def,of_apply,RingHom.id_apply]
        split <;> ring }
  have inj : Function.Injective f := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    rintro ⟨X,a,b,d⟩ hu
    have ha : a o = 0 := congrArg Prod.snd hu
    have q (i j : ι) : X.val i j + a i + b j + (if i = j then d i else 0) = 0 :=
      congrArg (fun u => u.1 i j) hu
    have diag (i) : a i + b i + d i = 0 := by
      simpa [(p _ X.property i).1] using q i i
    have row (i) : 12 * a i + (∑ j, b j) + d i = 0 := by
      have t := sum_eq_zero (s := univ) (fun j _ => q i j)
      simpa [sum_add_distrib,(p _ X.property i).2.1,n] using t
    have col (i) : 12 * b i + (∑ j, a j) + d i = 0 := by
      have t := sum_eq_zero (s := univ) (fun j _ => q j i)
      simp [sum_add_distrib,(p _ X.property i).2.2,n] at t
      linarith
    have a0 : a = 0 := by
      funext i
      change a i = 0
      linarith only [ha,row i,row o,col i,col o,diag i,diag o]
    subst a
    have b0 : b = 0 := by
      funext i
      have c := col i
      have e := diag i
      simp only [Pi.zero_apply,sum_const_zero] at c e ⊢
      linarith
    subst b
    have d0 : d = 0 := by
      funext i
      simpa using diag i
    subst d
    have x0 : X = 0 := by
      apply Subtype.ext
      ext i j
      simpa using q i j
    subst X
    rfl
  have t := LinearMap.finrank_le_finrank_of_injective inj
  simp [finrank_prod,finrank_matrix,n] at t
  omega

end Margins

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V} {Y : Matrix V V ℚ}

def edgeWindow (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  G.neighborFinset x ∪ G.neighborFinset y

def windowRead (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Matrix V V ℚ →ₗ[ℚ] Matrix ↥(edgeWindow G x y) ↥(edgeWindow G x y) ℚ where
  toFun Y := Y.submatrix Subtype.val Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def windowHidden (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  squareSpace G ⊓ LinearMap.ker (windowRead G x y)

def windowBlock (σ : ↥(exterior G x y z) ≃ ↥(exterior G y x z)) :
    Matrix V V ℚ →ₗ[ℚ] Matrix ↥(exterior G x y z) ↥(exterior G x y z) ℚ where
  toFun Y := Y.submatrix Subtype.val (fun i => (σ i).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma window_matching (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) :
    ∃ σ : ↥(exterior G x y z) ≃ ↥(exterior G y x z), ∀ i, G.Adj i.val (σ i).val := by
  have t (i : ↥(exterior G x y z)) : ∃ j : ↥(exterior G y x z), G.Adj i.val j.val := by
    obtain ⟨j,⟨m,r⟩,_⟩ := Transport.other_corner h e a b i.property
    exact ⟨⟨j,m⟩,r⟩
  choose f hf using t
  have fi : Function.Injective f := by
    intro i j ij
    have r := Transport.other_corner h e.symm b a (f j).property
    apply Subtype.ext
    apply r.unique
    · exact ⟨i.property,ij ▸ (hf i).symm⟩
    exact ⟨j.property,(hf j).symm⟩
  have k : Fintype.card ↥(exterior G x y z) = Fintype.card ↥(exterior G y x z) := by
    rw [Fintype.card_coe,Fintype.card_coe,twelve_side h e a b,twelve_side h e.symm b a]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,k⟩),hf⟩

lemma window_row (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (p : Y ∈ zeroColumn G x) (q : Y ∈ zeroColumn G y)
    (i : ↥(exterior G x y z)) : ∑ j : ↥(exterior G y x z), Y i.val j.val = 0 := by
  have w : shift G Y = 0 := q.1.2.2
  have s := congrArg (fun M => M i.val y) w
  have az : (G.adjMatrix ℚ * Y) i.val y = 0 := by
    simp [Matrix.mul_apply,column_vanish q]
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,az,zero_add,column_vanish q,add_zero,
    _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at s
  have m : x ∈ G.neighborFinset y := by simpa using e.symm
  have n : z ∈ (G.neighborFinset y).erase x := mem_erase.mpr ⟨a.ne.symm,by simpa using b⟩
  have g : G.Adj x i.val := by
    have t := i.property
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at t
    exact t.2.2
  rw [sum_coe_sort (exterior G y x z) (Y i.val),exterior]
  have r := sum_erase_add _ (Y i.val) m
  have t := sum_erase_add _ (Y i.val) n
  rw [column_vanish p,add_zero] at r
  rw [column_block h p g a,add_zero] at t
  exact t.trans (r.trans s)

theorem window_block_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z)
    (σ : ↥(exterior G x y z) ≃ ↥(exterior G y x z)) (t : ∀ i, G.Adj i.val (σ i).val) :
    finrank ℚ ((zeroPair G x y).map (windowBlock σ)) ≤ 109 := by
  apply hollow_margin_rank (by rw [Fintype.card_coe,twelve_side h e.symm b a])
  rintro X ⟨Y,p,rfl⟩ i
  rw [zero_pair_iff h e] at p
  have s : Opposed G Y := p.1.1.1
  refine ⟨s.edge (t i),?_,?_⟩
  · exact (Equiv.sum_comp σ (fun j => Y i.val j.val)).trans (window_row h e a b p.1 p.2 i)
  have f := window_row h e.symm b a p.2 p.1 (σ i)
  rw [← f]
  exact sum_congr rfl fun j _ => s.symm.apply _ _

lemma column_of_block (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G)
    (w : ∀ i j, G.Adj x i → G.Adj x j → Y i j = 0) : Y ∈ zeroColumn G x := by
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  have s : Opposed G Y := p.1
  funext i
  obtain ⟨n,d⟩ := Diagonal.mem_across.mp i.property
  obtain ⟨u,v,t,a,b,c,f,_⟩ := two_parents h n d
  change Y i.val x = 0
  have m : circuit G i.val u x v := ⟨n.symm,t,b,a.symm,c,f.symm⟩
  rw [s.square m,w u v a c,neg_zero]

lemma window_hidden_iff :
    Y ∈ windowHidden G x y ↔ Y ∈ squareSpace G ∧
      ∀ i j, (G.Adj x i ∨ G.Adj y i) → (G.Adj x j ∨ G.Adj y j) → Y i j = 0 := by
  constructor
  · intro p
    refine ⟨p.1,fun i j a b => ?_⟩
    have w : windowRead G x y Y = 0 := p.2
    exact Matrix.ext_iff.mpr w ⟨i,by simpa [edgeWindow] using a⟩
      ⟨j,by simpa [edgeWindow] using b⟩
  rintro ⟨p,w⟩
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  ext i j
  exact w i.val j.val (by simpa [edgeWindow] using i.property)
    (by simpa [edgeWindow] using j.property)

theorem window_kernel (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z)
    (σ : ↥(exterior G x y z) ≃ ↥(exterior G y x z)) :
    windowHidden G x y = zeroPair G x y ⊓ LinearMap.ker (windowBlock σ) := by
  ext Y
  rw [window_hidden_iff,zero_pair_iff h e]
  constructor
  · rintro ⟨p,w⟩
    refine ⟨⟨column_of_block h p (fun i j u v => w i j (Or.inl u) (Or.inl v)),
      column_of_block h p (fun i j u v => w i j (Or.inr u) (Or.inr v))⟩,
      LinearMap.mem_ker.mpr ?_⟩
    ext i j
    have u := i.property
    have v := (σ j).property
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at u v
    exact w i.val (σ j).val (Or.inl u.2.2) (Or.inr v.2.2)
  rintro ⟨⟨p,q⟩,k⟩
  have s : Opposed G Y := p.1.1
  have r (i j) (u : G.Adj x i) (v : G.Adj y j) : Y i j = 0 := by
    by_cases iy : i = y
    · rw [iy,s.symm.apply,column_vanish q]
    by_cases iz : i = z
    · rw [iz,column_block h q b v]
    by_cases jx : j = x
    · rw [jx,column_vanish p]
    by_cases jz : j = z
    · rw [jz,column_block h p u a]
    have n : i ∈ exterior G x y z := by simp [exterior,iy,iz,u]
    have m : j ∈ exterior G y x z := by simp [exterior,jx,jz,v]
    obtain ⟨l,hl⟩ := σ.surjective ⟨j,m⟩
    have o : Y i (σ l).val = 0 :=
      Matrix.ext_iff.mpr (show windowBlock σ Y = 0 from k) ⟨i,n⟩ l
    rw [hl] at o
    exact o
  refine ⟨p.1,fun i j u v => ?_⟩
  rcases u with u|u <;> rcases v with v|v
  · exact column_block h p u v
  · exact r i j u v
  · rw [s.symm.apply,r j i v u]
  exact column_block h q u v

theorem window_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ ((squareSpace G).map (windowRead G x y)) ≤ 263 := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  obtain ⟨σ,t⟩ := window_matching h e a b
  have r := restrict_rank (squareSpace G) (windowRead G x y)
  have f := restrict_rank (squareSpace G) (readColumn G x)
  have g := restrict_rank (zeroColumn G x) (secondColumn G x y)
  have d := restrict_rank (zeroPair G x y) (windowBlock σ)
  rw [← window_kernel h e a b σ] at d
  change _ + finrank ℚ (windowHidden G x y) = _ at r
  change _ + finrank ℚ (zeroPair G x y) = _ at g
  change _ + finrank ℚ (zeroColumn G x) = _ at f
  have u := full_column_rank h x
  have v := second_column_rank h e
  have w := window_block_rank h e a b σ t
  omega

theorem window_upper (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (squareSpace G) ≤ 263 + finrank ℚ (windowHidden G x y) := by
  exact (restrict_rank (squareSpace G) (windowRead G x y)).symm.le.trans
    (Nat.add_le_add_right (window_rank h e) _)

end Conway99.Correspondence
