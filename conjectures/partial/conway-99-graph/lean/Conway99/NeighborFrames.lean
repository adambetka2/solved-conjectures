module

public import Conway99.PetersenWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V}

local notation "A" => G.adjMatrix ℚ

open Classical in
noncomputable def corner (G : _root_.SimpleGraph V) (x y z : V) : V :=
  if e : ∃ u, circuit G x y u z then e.choose else x

lemma corner_unique (h : G.IsSRGWith 99 14 1 2) (q : circuit G x y u z) : corner G x y z = u := by
  have e : ∃ u, circuit G x y u z := ⟨u,q⟩
  rw [corner,dite_eq_left e]
  have r := e.choose_spec
  have m : e.choose ∈ Diagonal.common G y z :=
    Diagonal.mem_common.mpr ⟨r.2.2.2.1,r.2.2.2.2.1.symm⟩
  rw [q.rot.parents h,mem_insert,mem_singleton] at m
  exact m.resolve_right r.1.symm

lemma label_circuit (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x y) (b : G.Adj x z) (n : y ≠ z)
    (m : ¬ G.Adj y z) : circuit G x y (corner G x y z) z := by
  have t := Diagonal.two h (Diagonal.mem_across.mpr ⟨n,m⟩)
  obtain ⟨u,p,q⟩ := exists_mem_ne (by rw [t]; norm_num) x
  have c := Diagonal.mem_common.mp p
  have r : circuit G x y u z := ⟨q.symm,n,a,c.1,c.2.symm,b.symm⟩
  rwa [corner_unique h r]

lemma corner_comm (h : G.IsSRGWith 99 14 1 2) (x y z : V) : corner G x y z = corner G x z y := by
  by_cases e : ∃ u, circuit G x y u z
  · obtain ⟨u,q⟩ := e
    rw [corner_unique h q,corner_unique h q.rev]
  have f : ¬ ∃ u, circuit G x z u y := fun ⟨u,q⟩ => e ⟨u,q.rev⟩
  rw [corner,corner,dite_eq_right e,dite_eq_right f]

def isFrame (G : _root_.SimpleGraph V) (x : V) (p : Fin 5 → V) : Prop :=
  (∀ i, G.Adj x (p i)) ∧ ∀ i j, i ≠ j → p i ≠ p j ∧ ¬ G.Adj (p i) (p j)

instance (x : V) (p : Fin 5 → V) : Decidable (isFrame G x p) := by unfold isFrame; infer_instance

def lo : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def hi : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

noncomputable def pairCorner (G : _root_.SimpleGraph V) (x : V) (p : Fin 5 → V) (a : Fin 10) : V :=
  corner G x (p (lo a)) (p (hi a))

variable {p : Fin 5 → V}

lemma frame_circuit (h : G.IsSRGWith 99 14 1 2) (f : isFrame G x p) (a : Fin 10) :
    circuit G x (p (lo a)) (pairCorner G x p a) (p (hi a)) := by
  have n : lo a ≠ hi a := by revert a; decide
  exact label_circuit h (f.1 _) (f.1 _) (f.2 _ _ n).1 (f.2 _ _ n).2

lemma frame_touch (h : G.IsSRGWith 99 14 1 2) (f : isFrame G x p) (a : Fin 10) (i : Fin 5) :
    G.Adj (p i) (pairCorner G x p a) ↔ i = lo a ∨ i = hi a := by
  have q := frame_circuit h f a
  constructor
  · intro e
    have m : p i ∈ Diagonal.common G x (pairCorner G x p a) :=
      Diagonal.mem_common.mpr ⟨f.1 i,e.symm⟩
    rw [q.parents h,mem_insert,mem_singleton] at m
    by_contra n
    push Not at n
    rcases m with m|m
    · exact (f.2 _ _ n.1).1 m
    exact (f.2 _ _ n.2).1 m
  rintro (rfl|rfl)
  · exact q.2.2.2.1
  exact q.2.2.2.2.1.symm

noncomputable def patch (G : _root_.SimpleGraph V) (x : V) (p : Fin 5 → V) :
    Option (Fin 5 ⊕ Fin 10) → V
  | none => x
  | some (.inl i) => p i
  | some (.inr a) => pairCorner G x p a

lemma patch_injective (h : G.IsSRGWith 99 14 1 2) (f : isFrame G x p) :
    Function.Injective (patch G x p) := by
  have c := frame_circuit h f
  have m (a : Fin 10) : ¬ G.Adj x (pairCorner G x p a) := (c a).missing h
  rintro (_|i|a) (_|j|b) e <;> simp only [patch] at e
  · rfl
  · exact ((f.1 j).ne e).elim
  · exact ((c b).1 e).elim
  · exact ((f.1 i).ne e.symm).elim
  · by_cases n : i = j
    · rw [n]
    exact ((f.2 _ _ n).1 e).elim
  · exact (m b (e ▸ f.1 i)).elim
  · exact ((c a).1 e.symm).elim
  · exact (m a (e ▸ f.1 j)).elim
  · have i := (frame_touch h f b (lo a)).mp (e ▸ (frame_touch h f a (lo a)).mpr (.inl rfl))
    have j := (frame_touch h f b (hi a)).mp (e ▸ (frame_touch h f a (hi a)).mpr (.inr rfl))
    have k : ∀ a b : Fin 10, (lo a = lo b ∨ lo a = hi b) → (hi a = lo b ∨ hi a = hi b) → a = b := by
      decide
    rw [k a b i j]

noncomputable def cornerBit (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (p : Fin 5 → V)
    (a b : Fin 10) : ℤ := if G.Adj (pairCorner G x p a) (pairCorner G x p b) then 1 else 0

lemma frame_degrees (h : G.IsSRGWith 99 14 1 2) (f : isFrame G x p) :
    ∑ a, (degree (cornerBit G x p) a ^ 2 + 2 * degree (cornerBit G x p) a) ≤ 108 := by
  let w := pairCorner G x p
  have t := dense_excess h (patch G x p) (patch_injective h f)
  have c := frame_circuit h f
  have ap (i : Fin 5) (a : Fin 10) : A (p i) (w a) = if i = lo a ∨ i = hi a then 1 else 0 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    simp only [w,frame_touch h f]
  have pa (i : Fin 5) (a : Fin 10) : A (w a) (p i) = if i = lo a ∨ i = hi a then 1 else 0 := by
    rw [← ap]
    exact (G.isSymm_adjMatrix (α := ℚ)).apply _ _
  have xp (i : Fin 5) : A x (p i) = 1 := by simp [f.1 i]
  have px (i : Fin 5) : A (p i) x = 1 := by simp [(f.1 i).symm]
  have pp (i j : Fin 5) : A (p i) (p j) = 0 := by
    by_cases n : i = j
    · simp [n]
    simp [(f.2 i j n).2]
  have xw (a : Fin 10) : A x (w a) = 0 := by simp [w,(c a).missing h]
  have wx (a : Fin 10) : A (w a) x = 0 := by
    have m := (c a).missing h
    simp [w,_root_.SimpleGraph.adj_comm _ _ x,m]
  have s1 (i : Fin 5) : ∑ a : Fin 10, (if i = lo a ∨ i = hi a then (1 : ℚ) else 0) = 4 := by
    rw [sum_boole]
    have : ∀ i : Fin 5, #{a : Fin 10 | i = lo a ∨ i = hi a} = 4 := by decide
    rw [this]; norm_num
  have s2 (a : Fin 10) : ∑ i : Fin 5, (if i = lo a ∨ i = hi a then (1 : ℚ) else 0) = 2 := by
    rw [sum_boole]
    have : ∀ a : Fin 10, #{i : Fin 5 | i = lo a ∨ i = hi a} = 2 := by decide
    rw [this]; norm_num
  have l (a : Fin 10) : (degree (cornerBit G x p) a : ℚ) ≤ ∑ b, A (w a) (w b) := by
    have k : ∀ a, Function.Injective (near a) := by decide
    rw [degree]
    push_cast
    calc ∑ s, ((cornerBit G x p a (near a s) : ℤ) : ℚ) = ∑ s, A (w a) (w (near a s)) := by
          refine sum_congr rfl fun s _ => ?_
          rw [cornerBit,_root_.SimpleGraph.adjMatrix_apply]
          push_cast
          rfl
      _ = ∑ b ∈ univ.image (near a), A (w a) (w b) :=
          (sum_image (f := fun b => A (w a) (w b)) fun _ _ _ _ e => k a e).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun b => by
          rw [_root_.SimpleGraph.adjMatrix_apply]
          split <;> norm_num
  have d (a : Fin 10) : 0 ≤ degree (cornerBit G x p) a := sum_nonneg fun s _ => by
    unfold cornerBit
    split <;> norm_num
  simp only [Fintype.sum_option,Fintype.sum_sum_type,patch,Fintype.card_option,Fintype.card_sum,
    Fintype.card_fin] at t
  change _ + (_ + ∑ a, ((A (w a) x + (∑ i, A (w a) (p i) + ∑ b, A (w a) (w b))) ^ 2 -
    2 * (A (w a) x + (∑ i, A (w a) (p i) + ∑ b, A (w a) (w b))) + 20)) ≤ _ at t
  have sx : (A x x + (∑ i, A x (p i) + ∑ b, A x (pairCorner G x p b))) = 5 := by
    have r : ∑ b, A x (pairCorner G x p b) = 0 := sum_eq_zero fun b _ => xw b
    rw [r]
    simp only [xp,sum_const,card_univ,Fintype.card_fin,_root_.SimpleGraph.adjMatrix_apply,
      _root_.SimpleGraph.irrefl]
    norm_num
  have sp (i : Fin 5) : (A (p i) x + (∑ j, A (p i) (p j) + ∑ b, A (p i) (pairCorner G x p b))) = 5 := by
    have r : ∑ b, A (p i) (pairCorner G x p b) = 4 := by
      rw [← s1 i]
      exact sum_congr rfl fun b _ => ap i b
    rw [r,px]
    simp only [pp,sum_const_zero]
    norm_num
  rw [sx] at t
  simp only [sp,wx,pa,s2,sum_const,card_univ,Fintype.card_fin] at t
  have r : ∑ a, (((degree (cornerBit G x p) a : ℤ) : ℚ) ^ 2 + 2 * degree (cornerBit G x p) a + 20) ≤
      ∑ a, ((0 + (2 + ∑ b, A (w a) (w b))) ^ 2 - 2 * (0 + (2 + ∑ b, A (w a) (w b))) + 20) := by
    refine sum_le_sum fun a _ => ?_
    have i : (0 : ℚ) ≤ degree (cornerBit G x p) a := by exact_mod_cast d a
    nlinarith [l a]
  have q : (∑ a, (((degree (cornerBit G x p) a : ℤ) : ℚ) ^ 2 + 2 * degree (cornerBit G x p) a)) ≤ 108 := by
    rw [sum_add_distrib] at r
    simp only [sum_const,card_univ,Fintype.card_fin] at r
    norm_num at t r
    linarith
  exact_mod_cast q

lemma frame_weights (h : G.IsSRGWith 99 14 1 2) (f : isFrame G x p) :
    pairSum (fun a b => cornerBit G x p a b * penalty (degree (cornerBit G x p) a +
      degree (cornerBit G x p) b - 2)) ≤ 0 := by
  refine petersen_weights ?_ ?_ (frame_degrees h f)
  · intro a b
    simp only [cornerBit,_root_.SimpleGraph.adj_comm]
  · intro a b
    unfold cornerBit
    split <;> simp

noncomputable def meet (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l : V) : ℤ :=
  if G.Adj (corner G x i k) (corner G x j l) then 1 else 0

noncomputable def readings (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l b : V) : ℤ :=
  meet G x i k j b + meet G x i k l b + meet G x j l i b + meet G x j l k b

noncomputable def meetWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (p : Fin 5 → V) : ℤ :=
  meet G x (p 0) (p 1) (p 2) (p 3) * penalty (readings G x (p 0) (p 1) (p 2) (p 3) (p 4))

lemma meet_first (h : G.IsSRGWith 99 14 1 2) (x i k j l : V) : meet G x k i j l = meet G x i k j l := by
  rw [meet,meet,corner_comm h]

lemma meet_second (h : G.IsSRGWith 99 14 1 2) (x i k j l : V) : meet G x i k l j = meet G x i k j l := by
  rw [meet,meet,corner_comm h x j l]

lemma meet_swap (x i k j l : V) : meet G x j l i k = meet G x i k j l := by
  simp only [meet,_root_.SimpleGraph.adj_comm]

def fifth : Fin 10 → Fin 3 → Fin 5 :=
  ![![4,3,2],![4,3,1],![4,2,1],![3,2,1],![4,3,0],![4,2,0],![3,2,0],![4,1,0],![3,1,0],![2,1,0]]

def place (a : Fin 10) (s : Fin 3) : Fin 5 → Fin 5 :=
  ![lo a,hi a,lo (near a s),hi (near a s),fifth a s]

lemma place_bijective : ∀ a s, Function.Bijective (place a s) := by decide

lemma place_readings (M : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ)
    (g : ∀ i k j l, M i k l j = M i k j l) (w : ∀ i k j l, M j l i k = M i k j l) (a : Fin 10)
    (s : Fin 3) (o : M (lo a) (hi a) (lo (near a s)) (hi (near a s)) = 1) :
    M (lo a) (hi a) (lo (near a s)) (fifth a s) + M (lo a) (hi a) (hi (near a s)) (fifth a s) +
      M (lo (near a s)) (hi (near a s)) (lo a) (fifth a s) +
        M (lo (near a s)) (hi (near a s)) (hi a) (fifth a s) =
      ∑ t, M (lo a) (hi a) (lo (near a t)) (hi (near a t)) +
        ∑ t, M (lo (near a s)) (hi (near a s)) (lo (near (near a s) t)) (hi (near (near a s) t)) - 2 := by
  simp only [Fin.sum_univ_three]
  fin_cases a <;> fin_cases s <;>
    simp [lo,hi,near,fifth,g,w] at o ⊢ <;> linarith

lemma place_weight (h : G.IsSRGWith 99 14 1 2) (x : V) (p : Fin 5 → V) (a : Fin 10) (s : Fin 3) :
    meetWeight G x (p ∘ place a s) = cornerBit G x p a (near a s) *
      penalty (degree (cornerBit G x p) a + degree (cornerBit G x p) (near a s) - 2) := by
  have b (a c : Fin 10) : cornerBit G x p a c = meet G x (p (lo a)) (p (hi a)) (p (lo c)) (p (hi c)) := rfl
  have e : meetWeight G x (p ∘ place a s) = meet G x (p (lo a)) (p (hi a)) (p (lo (near a s)))
      (p (hi (near a s))) * penalty (readings G x (p (lo a)) (p (hi a)) (p (lo (near a s)))
        (p (hi (near a s))) (p (fifth a s))) := rfl
  rw [e,b]
  by_cases m : meet G x (p (lo a)) (p (hi a)) (p (lo (near a s))) (p (hi (near a s))) = 0
  · rw [m,zero_mul,zero_mul]
  have o : meet G x (p (lo a)) (p (hi a)) (p (lo (near a s))) (p (hi (near a s))) = 1 := by
    unfold meet at m ⊢
    split_ifs at m ⊢ <;> simp_all
  congr 2
  exact place_readings (fun i k j l => meet G x (p i) (p k) (p j) (p l))
    (fun _ _ _ _ => meet_second h _ _ _ _ _)
    (fun _ _ _ _ => meet_swap _ _ _ _ _) a s o

theorem frame_sum (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ p : Fin 5 → V with isFrame G x p, meetWeight G x p ≤ 0 := by
  have r (a : Fin 10) (s : Fin 3) : ∑ p : Fin 5 → V with isFrame G x p, meetWeight G x (p ∘ place a s) =
      ∑ p : Fin 5 → V with isFrame G x p, meetWeight G x p := by
    let e := Equiv.ofBijective _ (place_bijective a s)
    refine sum_equiv (e.symm.arrowCongr (Equiv.refl V)) ?_ fun p _ => rfl
    intro p
    simp only [mem_filter,mem_univ,true_and]
    change isFrame G x p ↔ isFrame G x (p ∘ e)
    constructor
    · exact fun f => ⟨fun i => f.1 _,fun i j n => f.2 _ _ fun m => n (e.injective m)⟩
    · intro f
      refine ⟨fun i => ?_,fun i j n => ?_⟩
      · have := f.1 (e.symm i); simpa using this
      · have := f.2 (e.symm i) (e.symm j) fun m => n (e.symm.injective m); simpa using this
  have t : ∑ p : Fin 5 → V with isFrame G x p, ∑ a, ∑ s, meetWeight G x (p ∘ place a s) ≤ 0 := by
    refine sum_nonpos fun p m => ?_
    simp only [place_weight h]
    exact frame_weights h (mem_filter.mp m).2
  rw [sum_comm] at t
  simp only [sum_comm (s := univ.filter (isFrame G x)),r,sum_const,card_univ,Fintype.card_fin] at t
  simp only [nsmul_eq_mul] at t
  push_cast at t
  linarith

end Conway99.Correspondence
