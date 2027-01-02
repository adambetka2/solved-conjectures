module

public import Conway99.OuterDual
public import Conway99.LineLoss
public import Conway99.WindowRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T E F S : Finset V} {X : Matrix V V ℚ} {i j x y z u v : V}
  {P : Submodule ℚ (Matrix V V ℚ)}

def outerPin (P : Submodule ℚ (Matrix V V ℚ)) (i : V) :=
  P ⊓ LinearMap.ker (pairCutColumn i)

def outerPrincipal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T F : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ outerDual G (outerPoints G T \ F) ∧
    (∀ i ∈ T, ∀ j, X j i = 0) ∧ ∀ i ∉ outerPoints G T, ∀ j ∉ outerPoints G T, X i j = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,
    fun i a j => by simp [p.2.1 i a j,q.2.1 i a j],
    fun i a j b => by simp [p.2.2 i a j b,q.2.2 i a j b]⟩
  smul_mem' := fun c _ p => ⟨Submodule.smul_mem _ c p.1,
    fun i a j => by simp [p.2.1 i a j],
    fun i a j b => by simp [p.2.2 i a j b]⟩

def OuterPrincipalBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      finrank ℚ (outerTest G T E F) ≤ 486 + finrank ℚ (outerPrincipal G T F)

omit [Fintype V] [DecidableEq V] in
lemma outer_pin_zero (p : X ∈ outerPin P i) (j : V) : X j i = 0 :=
  congrFun (show pairCutColumn i X = 0 from p.2) j

lemma outer_pin_block (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G)
    (w : ∀ k, X k x = 0) (a : G.Adj x i) (b : G.Adj x j) : X i j = 0 := by
  obtain ⟨s,d,e,f,_⟩ := (dual_iff h).mp p
  by_cases n : i = j
  · rw [n,d]
  by_cases g : G.Adj i j
  · exact e g
  obtain ⟨u,v,c⟩ := circuit_of_across h (mem_across.mpr ⟨n,g⟩)
  have l : x ∈ common G i j := mem_common.mpr ⟨a.symm,b.symm⟩
  rw [c.parents h,mem_insert,mem_singleton] at l
  rw [f c]
  rcases l with rfl|rfl
  · rw [s.apply,w]
  exact w _

lemma outer_pin_cost (h : G.IsSRGWith 99 14 1 2) (p : P ≤ centeredDual G) (x : V)
    (D : Finset V) (w : ∀ X ∈ P, ∀ i ∉ D, X i x = 0) :
    finrank ℚ P ≤ D.card - 1 + finrank ℚ (outerPin P x) := by
  let f : Matrix V V ℚ →ₗ[ℚ] (↥D → ℚ) :=
    { toFun := fun Y i => Y i x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have l : P ⊓ LinearMap.ker f ≤ outerPin P x := by
    intro Y a
    refine ⟨a.1,LinearMap.mem_ker.mpr ?_⟩
    funext i
    by_cases m : i ∈ D
    · exact congrFun (show f Y = 0 from a.2) ⟨i,m⟩
    exact w Y a.1 i m
  have b : finrank ℚ (P.map f) ≤ D.card - 1 := by
    by_cases n : D.card = 0
    · have a := (P.map f).finrank_le
      rw [finrank_pi,Fintype.card_coe,n] at a
      omega
    have r : P.map f < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun k => ?_
      obtain ⟨Y,q,t⟩ : (fun _ => (1 : ℚ)) ∈ P.map f := by rw [k]; trivial
      have s := ((dual_iff h).mp (p q).1).1
      have a := congrArg (fun M => M x x) (centered_rows h (p q))
      have total : ∑ i, f Y i = 0 := by
        change ∑ i : ↥D, Y i x = 0
        rw [sum_coe_sort D (fun i => Y i x),sum_subset (subset_univ D) (fun i _ => w Y q i)]
        simp only [Matrix.mul_apply,TriangleForest.onesMatrix,of_apply,mul_one,Matrix.zero_apply] at a
        exact (sum_congr rfl fun i _ => s.apply x i).trans a
      rw [t,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at total
      exact n (by exact_mod_cast total)
    have a := Submodule.finrank_lt_finrank_of_lt r
    rw [finrank_top,finrank_pi,Fintype.card_coe] at a
    omega
  have a := restrict_rank P f
  have c := Submodule.finrank_mono l
  omega

lemma outer_pin_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G)
    (w : ∀ k, X k x = 0) (e : G.Adj x y) (m : i ∉ pairSites G x y) : X i y = 0 := by
  obtain ⟨_,d,b,_⟩ := (dual_iff h).mp p
  by_cases a : x = i
  · rw [← a,b e]
  by_cases f : y = i
  · rw [← f,d]
  by_cases r : G.Adj x i
  · exact outer_pin_block h p w r e
  by_cases t : G.Adj y i
  · exact b t.symm
  exact False.elim (m (mem_inter.mpr ⟨mem_across.mpr ⟨a,r⟩,mem_across.mpr ⟨f,t⟩⟩))

lemma outer_triangle_cost (h : G.IsSRGWith 99 14 1 2) (p : P ≤ centeredDual G)
    (t : G.IsNClique 3 ({x,y,z} : Finset V)) (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) :
    finrank ℚ P ≤ 213 + finrank ℚ (outerPin (outerPin (outerPin P x) y) z) := by
  have r := outer_pin_cost h p x (across G x) (by
    intro X q i m
    obtain ⟨_,d,e,_⟩ := (dual_iff h).mp (p q).1
    by_cases k : x = i
    · rw [← k,d]
    exact e (show G.Adj x i from by_contra fun n => m (mem_across.mpr ⟨k,n⟩)).symm)
  have s := outer_pin_cost h (show outerPin P x ≤ centeredDual G from inf_le_left.trans p)
    y (pairSites G x y) (fun _ q _ => outer_pin_pair h (p q.1).1 (outer_pin_zero q) a)
  have u := outer_pin_cost h (show outerPin (outerPin P x) y ≤ centeredDual G from
      fun _ q => p q.1.1) z (outerPoints G {x,y,z}) (by
    intro X q i m
    have v := (p q.1.1).1
    by_contra ne
    have g : i ∈ pairSites G x z := by
      by_contra l
      exact ne (outer_pin_pair h v (outer_pin_zero q.1) b l)
    have f : i ∈ pairSites G y z := by
      by_contra l
      exact ne (outer_pin_pair h v (outer_pin_zero q) c l)
    obtain ⟨dx,nx⟩ := mem_across.mp (mem_inter.mp g).1
    obtain ⟨dy,ny⟩ := mem_across.mp (mem_inter.mp f).1
    obtain ⟨dz,nz⟩ := mem_across.mp (mem_inter.mp g).2
    exact m (outer_mem.mpr ⟨by simp [Ne.symm dx,Ne.symm dy,Ne.symm dz],by
      intro k l e
      simp only [mem_insert,mem_singleton] at l
      rcases l with rfl|rfl|rfl
      · exact nx e.symm
      · exact ny e.symm
      exact nz e.symm⟩))
  rw [count_across h] at r
  rw [pair_card h a] at s
  rw [outer_size h t] at u
  omega

def outerBlock (P : Submodule ℚ (Matrix V V ℚ)) (R C : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ P ∧ ∀ i ∈ R, ∀ j ∈ C, X i j = 0}
  zero_mem' := ⟨P.zero_mem,by simp⟩
  add_mem' := fun p q => ⟨P.add_mem p.1 q.1,fun i a j b => by simp [p.2 i a j b,q.2 i a j b]⟩
  smul_mem' := fun c _ p => ⟨P.smul_mem c p.1,fun i a j b => by simp [p.2 i a j b]⟩

lemma outer_wing_sum (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G)
    (w : ∀ i, X i x = 0) (m : ∀ i, X i y = 0) (n : ∀ i, X i z = 0)
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) (i : V) :
    ∑ j : ↥(exterior G x y z), X i j.val = 0 := by
  have v := congrArg (fun M => M i x) ((dual_iff h).mp p).2.2.2.2
  have ax : (G.adjMatrix ℚ * X) i x = 0 := by simp [Matrix.mul_apply,w]
  rw [ax,_root_.SimpleGraph.mul_adjMatrix_apply] at v
  have j : y ∈ G.neighborFinset x := by simpa using a
  have k : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨c.ne.symm,by simpa using b⟩
  have r := sum_erase_add _ (X i) j
  have s := sum_erase_add _ (X i) k
  rw [m,add_zero] at r
  rw [n,add_zero] at s
  rw [sum_coe_sort (exterior G x y z) (X i)]
  exact s.trans (r.trans v.symm)

lemma outer_block_cost (h : G.IsSRGWith 99 14 1 2)
    (p : ∀ X ∈ P, X ∈ squareDual G ∧ (∀ i, X i x = 0) ∧ (∀ i, X i y = 0) ∧ ∀ i, X i z = 0)
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) :
    finrank ℚ P ≤ 109 + finrank ℚ (outerBlock P (exterior G x y z) (exterior G y x z)) := by
  obtain ⟨σ,w⟩ := window_matching h a b c
  have e : finrank ℚ (P.map (windowBlock σ)) ≤ 109 := by
    apply hollow_margin_rank (by rw [Fintype.card_coe,twelve_side h a.symm c b])
    rintro Y ⟨Z,q,rfl⟩ i
    obtain ⟨s,r,t,u⟩ := p Z q
    obtain ⟨d,_,v,_⟩ := (dual_iff h).mp s
    refine ⟨v (w i),?_,?_⟩
    · exact (Equiv.sum_comp σ (fun j => Z i.val j.val)).trans
        (outer_wing_sum h s t r u a.symm c b i.val)
    exact (sum_congr rfl fun j _ => d.apply (σ i).val j.val).trans
      (outer_wing_sum h s r t u a b c (σ i).val)
  have f : P ⊓ LinearMap.ker (windowBlock σ) ≤
      outerBlock P (exterior G x y z) (exterior G y x z) := by
    intro Y q
    refine ⟨q.1,?_⟩
    intro i hi j hj
    obtain ⟨k,d⟩ := σ.surjective ⟨j,hj⟩
    have m := congrArg (fun M => M ⟨i,hi⟩ k) (show windowBlock σ Y = 0 from q.2)
    change Y i (σ k).val = 0 at m
    rwa [d] at m
  have r := restrict_rank P (windowBlock σ)
  have t := Submodule.finrank_mono f
  omega

lemma outer_block_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G)
    (r : ∀ i, X i x = 0) (s : ∀ i, X i y = 0) (t : ∀ i, X i z = 0)
    (b : ∀ i ∈ exterior G x y z, ∀ j ∈ exterior G y x z, X i j = 0)
    (a : G.Adj x i) (c : G.Adj y j) : X i j = 0 := by
  by_cases f : i = z
  · rw [f,((dual_iff h).mp p).1.apply,t]
  by_cases g : i = y
  · rw [g,((dual_iff h).mp p).1.apply,s]
  by_cases k : j = z
  · rw [k,t]
  by_cases m : j = x
  · rw [m,r]
  exact b i (by simp [exterior,f,g,a]) j (by simp [exterior,k,m,c])

theorem outer_principal_cost (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) (F : Finset V) :
    finrank ℚ (outerDual G (outerPoints G T \ F)) ≤ 540 + finrank ℚ (outerPrincipal G T F) := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp t.2
  have a : G.Adj x y := t.1 (by simp) (by simp) xy
  have b : G.Adj x z := t.1 (by simp) (by simp) xz
  have c : G.Adj y z := t.1 (by simp) (by simp) yz
  let R := outerDual G (outerPoints G {x,y,z} \ F)
  let P := outerPin (outerPin (outerPin R x) y) z
  let Q := outerBlock P (exterior G x y z) (exterior G y x z)
  let U := outerBlock Q (exterior G x z y) (exterior G z x y)
  let W := outerBlock U (exterior G y z x) (exterior G z y x)
  have d := outer_triangle_cost h (show R ≤ centeredDual G from inf_le_left) t a b c
  have k : ∀ X ∈ P, X ∈ squareDual G ∧ (∀ i, X i x = 0) ∧ (∀ i, X i y = 0) ∧ ∀ i, X i z = 0 :=
    fun _ p => ⟨p.1.1.1.1.1,outer_pin_zero p.1.1,outer_pin_zero p.1,outer_pin_zero p⟩
  have p : finrank ℚ P ≤ 109 + finrank ℚ Q := outer_block_cost h k a b c
  have q : finrank ℚ Q ≤ 109 + finrank ℚ U := outer_block_cost h (fun X l => by
    obtain ⟨m,r,s,w⟩ := k X l.1
    exact ⟨m,r,w,s⟩) b a c.symm
  have u : finrank ℚ U ≤ 109 + finrank ℚ W := outer_block_cost h (fun X l => by
    obtain ⟨m,r,s,w⟩ := k X l.1.1
    exact ⟨m,s,w,r⟩) c a.symm b.symm
  have i : W ≤ outerPrincipal G {x,y,z} F := by
    intro X v
    have l : X ∈ P := v.1.1.1
    obtain ⟨m,r,s,w⟩ := k X l
    have f (i) (mi : i ∈ ({x,y,z} : Finset V)) (j) : X j i = 0 := by
      simp only [mem_insert,mem_singleton] at mi
      rcases mi with rfl|rfl|rfl
      · exact r _
      · exact s _
      exact w _
    refine ⟨l.1.1.1,f,?_⟩
    intro i hi j hj
    have sym := ((dual_iff h).mp m).1
    by_cases im : i ∈ ({x,y,z} : Finset V)
    · rw [sym.apply,f _ im]
    by_cases jm : j ∈ ({x,y,z} : Finset V)
    · exact f _ jm _
    have near (d) (hd : d ∉ outerPoints G {x,y,z}) (n : d ∉ ({x,y,z} : Finset V)) :
        G.Adj x d ∨ G.Adj y d ∨ G.Adj z d := by
      by_contra! e
      apply hd
      refine outer_mem.mpr ⟨n,?_⟩
      intro k mk edge
      simp only [mem_insert,mem_singleton] at mk
      rcases mk with e₁|e₂|e₃
      · exact e.1 (e₁ ▸ edge.symm)
      · exact e.2.1 (e₂ ▸ edge.symm)
      exact e.2.2 (e₃ ▸ edge.symm)
    have e₁ {i j} := outer_block_zero (i := i) (j := j) h m r s w v.1.1.2
    have e₂ {i j} := outer_block_zero (i := i) (j := j) h m r w s v.1.2
    have e₃ {i j} := outer_block_zero (i := i) (j := j) h m s w r v.2
    rcases near i hi im with l₁|l₂|l₃ <;> rcases near j hj jm with g₁|g₂|g₃
    · exact outer_pin_block h m r l₁ g₁
    · exact e₁ l₁ g₂
    · exact e₂ l₁ g₃
    · exact (sym.apply j i).trans (e₁ g₁ l₂)
    · exact outer_pin_block h m s l₂ g₂
    · exact e₃ l₂ g₃
    · exact (sym.apply j i).trans (e₂ g₁ l₃)
    · exact (sym.apply j i).trans (e₃ g₂ l₃)
    exact outer_pin_block h m w l₃ g₃
  have l := Submodule.finrank_mono i
  change finrank ℚ R ≤ 540 + _
  change finrank ℚ R ≤ 213 + finrank ℚ P at d
  omega

theorem outer_principal_bound : OuterPrincipalBound := by
  intro V _ _ G _ h T E F t e
  have a := outer_dual_identity h T E F t e
  have b := line_twelve h t e
  have c := outer_principal_cost h t F
  omega

end Conway99.Correspondence
