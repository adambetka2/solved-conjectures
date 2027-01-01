module

public import Conway99.EdgeDefect

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b c k r g : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "Q" => trim G
local notation "O" => opposite G

lemma pattern_far {p q r : ℕ} (a : p + q ≤ 2) (b : q + r ≤ 2) (c : p + r ≤ 2) :
    2/9 * ((p : ℚ) * (p - 1) + q * (q - 1) + r * (r - 1)) ≤
      1/6 * ((2/3 * (p : ℚ) - 1/3 * q - 1/3 * r) ^ 2 + (2/3 * (q : ℚ) - 1/3 * r - 1/3 * p) ^ 2 +
        (2/3 * (r : ℚ) - 1/3 * p - 1/3 * q) ^ 2) := by
  have p2 : p ≤ 2 := by omega
  have q2 : q ≤ 2 := by omega
  have r2 : r ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> first | omega | norm_num

def edgeWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j z a : V) : ℚ :=
  -5/22 * (nearMark G i j z a * hubDefect G i j z a) + 1/6 * hubDefect G i j z a ^ 2

def edgeFloor (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j z a : V) : ℚ :=
  2/9 * (hubCount G i j a * (hubCount G i j a - 1)) +
    26/99 * (hubCount G i j a * G.adjMatrix ℚ a z)

lemma weight_near (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (ai : G.Adj a i) (aj : a ≠ j) (az : a ≠ z) :
    edgeFloor G i j z a + edgeFloor G j z i a + edgeFloor G z i j a =
      edgeWeight G i j z a + edgeWeight G j z i a + edgeWeight G z i j a := by
  have nj : ¬ G.Adj a j := fun e => az (Diagonal.unique h ij ai.symm e.symm iz jz)
  have nz : ¬ G.Adj a z := fun e => aj (Diagonal.unique h iz ai.symm e.symm ij jz.symm)
  have p := hub_near h ai j
  have r := hub_near h ai z
  have s : hubCount G z i a = 0 := by rw [hub_swap]; exact r
  have t : hubCount G j i a = 0 := by rw [hub_swap]; exact p
  have q := hub_single h ij iz jz ai aj nj
  obtain ⟨n,e⟩ := hub_integer h j z a
  rw [e] at q
  have m : n = 0 ∨ n = 1 := by
    have : n ≤ 1 := by exact_mod_cast q
    omega
  have e' : hubCount G z j a = n := by rw [hub_swap]; exact e
  simp only [edgeFloor,edgeWeight,nearMark,hubDefect,p,r,s,t,e,e',
    _root_.SimpleGraph.adjMatrix_apply,ai,nj,nz,↓reduceIte]
  rcases m with rfl|rfl <;> norm_num

lemma weight_corner (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z) :
    edgeFloor G i j z i + edgeFloor G j z i i + edgeFloor G z i j i =
      edgeWeight G i j z i + edgeWeight G j z i i + edgeWeight G z i j i := by
  obtain ⟨p,q⟩ := hub_corner h ij iz jz
  have r := (hub_corner h iz ij jz.symm).1
  have s : hubCount G z i i = 0 := by rw [hub_swap]; exact r
  have t : hubCount G j i i = 0 := by rw [hub_swap]; exact p
  have w : hubCount G z j i = 0 := by rw [hub_swap]; exact q
  simp only [edgeFloor,edgeWeight,hubDefect,p,q,r,s,t,w]
  norm_num

lemma weight_cycle (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (a : V) : edgeFloor G i j z a + edgeFloor G j z i a + edgeFloor G z i j a ≤
      edgeWeight G i j z a + edgeWeight G j z i a + edgeWeight G z i j a := by
  by_cases e1 : a = i
  · subst a; exact (weight_corner h ij iz jz).le
  by_cases e2 : a = j
  · subst a; linarith only [weight_corner h jz ij.symm iz.symm]
  by_cases e3 : a = z
  · subst a; linarith only [weight_corner h iz.symm jz.symm ij]
  by_cases n1 : G.Adj a i
  · exact (weight_near h ij iz jz n1 e2 e3).le
  by_cases n2 : G.Adj a j
  · linarith only [weight_near h jz ij.symm iz.symm n2 e3 e1]
  by_cases n3 : G.Adj a z
  · linarith only [weight_near h iz.symm jz.symm ij n3 e1 e2]
  obtain ⟨p,ep⟩ := hub_integer h i j a
  obtain ⟨q,eq⟩ := hub_integer h j z a
  obtain ⟨r,er⟩ := hub_integer h i z a
  have s1 := hub_share h ij iz jz e1 n1
  have s2 := hub_share h jz ij.symm iz.symm e2 n2
  have s3 := hub_share h iz.symm jz.symm ij e3 n3
  have w1 : hubCount G j i a = p := by rw [hub_swap]; exact ep
  have w2 : hubCount G z j a = q := by rw [hub_swap]; exact eq
  have w3 : hubCount G z i a = r := by rw [hub_swap]; exact er
  rw [ep,er] at s1
  rw [eq,w1] at s2
  rw [w3,w2] at s3
  have t := pattern_far (p := p) (q := q) (r := r)
    (by exact_mod_cast (show (p : ℚ) + q ≤ 2 by linarith only [s2]))
    (by exact_mod_cast (show (q : ℚ) + r ≤ 2 by linarith only [s3]))
    (by exact_mod_cast s1)
  simp only [edgeFloor,edgeWeight,nearMark,hubDefect,ep,eq,er,w1,w2,w3,
    _root_.SimpleGraph.adjMatrix_apply,n1,n2,n3,↓reduceIte]
  linarith only [t]

def triangleSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (F : V → V → V → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ z, if G.Adj i j ∧ G.Adj i z ∧ G.Adj j z then F i j z else 0

lemma triangle_rot (F : V → V → V → ℚ) :
    triangleSum G (fun i j z => F j z i) = triangleSum G F := by
  unfold triangleSum
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
  exact if_congr ⟨fun p => ⟨p.2.2,p.1.symm,p.2.1.symm⟩,fun p => ⟨p.2.1.symm,p.2.2.symm,p.1⟩⟩ rfl rfl

lemma triangle_mono {F H : V → V → V → ℚ}
    (p : ∀ i j z, G.Adj i j → G.Adj i z → G.Adj j z → F i j z ≤ H i j z) :
    triangleSum G F ≤ triangleSum G H :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun z _ => by
    split
    · next q => exact p i j z q.1 q.2.1 q.2.2
    · exact le_rfl

lemma triangle_add (F H : V → V → V → ℚ) :
    triangleSum G (fun i j z => F i j z + H i j z) = triangleSum G F + triangleSum G H := by
  unfold triangleSum
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => by
    split <;> ring

lemma triangle_scale (s : ℚ) (F : V → V → V → ℚ) :
    triangleSum G (fun i j z => s * F i j z) = s * triangleSum G F := by
  unfold triangleSum
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => by
    split <;> ring

lemma triangle_edge (h : G.IsSRGWith 99 14 1 2) (ij : G.Adj i j) (iz : G.Adj i z) (jz : G.Adj j z)
    (F : V → V → V → ℚ) :
    (∑ k, if G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then F i j k else 0) = F i j z := by
  rw [sum_eq_single z,ite_eq_left ⟨ij,iz,jz⟩]
  · intro k _ n
    exact ite_eq_right fun p => n (Diagonal.unique h ij p.2.1 p.2.2 iz jz)
  · simp

lemma triangle_count (h : G.IsSRGWith 99 14 1 2) : triangleSum G (fun _ _ _ => 1) = 1386 := by
  have t (i j : V) : (∑ k, if G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then (1 : ℚ) else 0) =
      if G.Adj i j then 1 else 0 := by
    by_cases e : G.Adj i j
    · obtain ⟨z,iz,jz⟩ := Diagonal.triangle h e
      rw [ite_eq_left e]
      exact triangle_edge h e iz jz fun _ _ _ => 1
    · rw [ite_eq_right e]
      exact sum_eq_zero fun k _ => ite_eq_right fun p => e p.1
  have s (i : V) : (∑ j, if G.Adj i j then (1 : ℚ) else 0) = 14 := by
    rw [sum_boole]
    have q := h.regular i
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree] at q
    have f : #{w | G.Adj i w} = 14 := by
      rw [← q]
      congr 1
      ext w
      simp
    rw [f]
    norm_num
  unfold triangleSum
  simp only [t,s,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

lemma triangle_hubs (h : G.IsSRGWith 99 14 1 2) :
    triangleSum G (fun i j z => ∑ a, hubCount G i j a * A a z) = 12 * ((prismPairs G).card : ℚ) :=
        by
  rw [← prism_around h]
  have t (i j : V) : (∑ z, if G.Adj i j ∧ G.Adj i z ∧ G.Adj j z then ∑ a, hubCount G i j a * A a z
      else 0) = ∑ b, ∑ c, if circuit G b i j c then prismWalk G b i j c else 0 := by
    by_cases e : G.Adj i j
    · obtain ⟨z,iz,jz⟩ := Diagonal.triangle h e
      rw [triangle_edge h e iz jz fun i j z => ∑ a, hubCount G i j a * A a z]
      simp only [hubCount,hubPair,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      split
      · next w =>
        obtain ⟨q,bq,cq⟩ := Diagonal.triangle h w.2.2.2.2.2.symm
        rw [prism_walk h w iz jz bq cq,← apex_sum h w.2.2.2.2.2.symm bq cq fun a => A a z]
        refine sum_congr rfl fun a _ => ?_
        rw [show A b c = 1 by simp [w.2.2.2.2.2.symm]]
        ring
      · exact sum_eq_zero fun a _ => by ring
    · rw [sum_eq_zero fun z _ => ite_eq_right fun p => e p.1]
      exact (sum_eq_zero fun b _ => sum_eq_zero fun c _ => ite_eq_right fun w => e w.2.2.2.1).symm
  unfold triangleSum aroundSum
  simp only [t]
  have s1 (i : V) : (∑ j, ∑ b, ∑ c, if circuit G b i j c then prismWalk G b i j c else 0) =
      ∑ b, ∑ j, ∑ c, if circuit G b i j c then prismWalk G b i j c else 0 := sum_comm
  simp only [s1]
  rw [sum_comm]

lemma hub_square (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, met w) ≤
      triangleSum G (fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1)) := by
  classical
  let H (x u y v : V) : ℚ := ∑ r, A r u * A r y * (hubCount G x v r - 1)
  have one : (∑ w : Walk G, met w) ≤ aroundSum G H := by
    rw [around_walks]
    refine sum_le_sum fun w _ => ?_
    obtain ⟨x,u,y,v,q,rfl⟩ := walk_cases w
    obtain ⟨r,ur,yr⟩ := Diagonal.triangle h q.2.2.2.1
    have e : H x u y v = hubCount G x v r - 1 := by
      have t := apex_sum h q.2.2.2.1 ur yr fun r => hubCount G x v r - 1
      exact t
    change met (Walk.of q) ≤ H x u y v
    rw [e]
    have nn (b : V) : 0 ≤ hubPair G x v r b := (pair_integer h x v r b).elim (fun e => e.ge)
      fun e => by rw [e]; norm_num
    have pu : hubPair G x v r u = 1 := by
      rw [pair_third h ur.symm yr.symm q.2.2.2.1,ite_eq_left]
      exact ⟨q.2.1,q.1,q.2.2.1.symm,q.2.2.2.2.2.symm,q.2.2.2.2.1.symm,q.2.2.2.1.symm⟩
    unfold met
    split
    · next m =>
      obtain ⟨r',g,k,c⟩ := m
      change Coincidence G r' u y g k x v at c
      have er : r' = r := Diagonal.unique h q.2.2.2.1 c.ru.symm c.ry.symm ur yr
      subst er
      have pg : hubPair G x v r' g = 1 := by
        rw [pair_third h c.rg c.rk c.gk,ite_eq_left]
        have vg : v ≠ g := fun i => (c.far h).2.2.1 (i ▸ c.vy.symm)
        have kx : x ≠ k := fun i => ((c.rev h).far h).2.2.1 (i ▸ c.xu.symm)
        exact ⟨vg.symm,kx,c.xg.symm,c.xv,c.vk,c.gk.symm⟩
      have t := sum_le_sum_of_subset_of_nonneg (f := hubPair G x v r')
        (subset_univ ({u,g} : Finset V)) fun b _ _ => nn b
      rw [sum_pair c.ug,pu,pg] at t
      change _ ≤ hubCount G x v r' at t
      linarith only [t]
    · have t := single_le_sum (f := hubPair G x v r) (fun b _ => nn b) (mem_univ u)
      rw [pu] at t
      change _ ≤ hubCount G x v r at t
      linarith only [t]
  refine one.trans (le_of_eq ?_)
  have inner (x v : V) : (∑ u, ∑ y, if circuit G x u y v then H x u y v else 0) =
      ∑ a, hubCount G x v a * (hubCount G x v a - 1) := by
    have t (a : V) : hubCount G x v a * (hubCount G x v a - 1) = ∑ u, ∑ y,
        if circuit G x u y v then A a u * A a y * (hubCount G x v a - 1) else 0 := by
      nth_rewrite 1 [hubCount]
      simp only [hubPair,sum_mul]
      refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
      have e : circuit G u x v y ↔ circuit G x u y v :=
        ⟨fun w => ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm⟩,
          fun w => ⟨w.2.1,w.1,w.2.2.1.symm,w.2.2.2.2.2.symm,w.2.2.2.2.1.symm,w.2.2.2.1.symm⟩⟩
      by_cases w : circuit G x u y v
      · rw [ite_eq_left (e.mpr w),ite_eq_left w,show A u y = 1 by simp [w.2.2.2.1]]
        ring
      · rw [ite_eq_right fun q => w (e.mp q),ite_eq_right w]
        ring
    simp only [t]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    split
    · rfl
    · simp
  have edge (x v : V) : (∑ z, if G.Adj x v ∧ G.Adj x z ∧ G.Adj v z then
      ∑ a, hubCount G x v a * (hubCount G x v a - 1) else 0) =
        ∑ u, ∑ y, if circuit G x u y v then H x u y v else 0 := by
    by_cases e : G.Adj x v
    · obtain ⟨z,xz,vz⟩ := Diagonal.triangle h e
      rw [inner]
      exact triangle_edge h e xz vz fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1)
    · rw [sum_eq_zero fun z _ => ite_eq_right fun p => e p.1]
      exact (sum_eq_zero fun u _ => sum_eq_zero fun y _ => ite_eq_right fun w =>
        e w.2.2.2.2.2.symm).symm
  unfold triangleSum aroundSum
  simp only [edge]
  refine sum_congr rfl fun x _ => ?_
  have s1 (u : V) : (∑ y, ∑ v, if circuit G x u y v then H x u y v else 0) =
      ∑ v, ∑ y, if circuit G x u y v then H x u y v else 0 := sum_comm
  simp only [s1]
  rw [sum_comm]

theorem edge_star (h : G.IsSRGWith 99 14 1 2) :
    140 + 208/297 * ((prismPairs G).card : ℚ) + 4/81 * ∑ w : Walk G, met w ≤
      entryNorm (starPart G ∘ₗ (O ∘ₗ Q)) := by
  let W (i j : V) : ℚ := entryPair (starPart G (O (Q (Matrix.single i j 1))))
    (starPart G (O (Q (Matrix.single i j 1))))
  let S (F : V → V → V → V → ℚ) : ℚ := triangleSum G fun i j z => ∑ a, F i j z a
  have wn (i j : V) : 0 ≤ W i j :=
    sum_nonneg fun p _ => sum_nonneg fun q _ => mul_self_nonneg _
  have a : triangleSum G (fun i j _ => W i j) ≤ entryNorm (starPart G ∘ₗ (O ∘ₗ Q)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    change _ ≤ W i j
    by_cases e : G.Adj i j
    · obtain ⟨z,iz,jz⟩ := Diagonal.triangle h e
      exact (triangle_edge h e iz jz fun i j _ => W i j).le
    · rw [sum_eq_zero fun z _ => ite_eq_right fun p => e p.1]
      exact wn i j
  have b := triangle_mono (G := G) (F := fun i j z => 2/9 * (5/11 * 1 + ∑ a, edgeWeight G i j z a))
    (H := fun i j _ => W i j) fun i j z ij iz jz => by
      have t := edge_value h ij iz jz
      rw [mul_one]
      exact t
  rw [triangle_scale (2/9) fun i j z => 5/11 * 1 + ∑ a, edgeWeight G i j z a,
    triangle_add (fun _ _ _ => 5/11 * 1) fun i j z => ∑ a, edgeWeight G i j z a,
    triangle_scale (5/11) fun _ _ _ => 1,triangle_count h] at b
  have cyc (F : V → V → V → V → ℚ) :
      triangleSum G (fun i j z => ∑ a, (F i j z a + F j z i a + F z i j a)) = 3 * S F := by
    have r1 := triangle_rot (G := G) fun i j z => ∑ a, F i j z a
    have r2 := triangle_rot (G := G) fun i j z => ∑ a, F j z i a
    simp only [sum_add_distrib]
    rw [triangle_add (fun i j z => (∑ a, F i j z a) + ∑ a, F j z i a) fun i j z => ∑ a, F z i j a,
      triangle_add (fun i j z => ∑ a, F i j z a) fun i j z => ∑ a, F j z i a,r2,r1]
    ring
  have d := triangle_mono (G := G)
    (F := fun i j z => ∑ a, (edgeFloor G i j z a + edgeFloor G j z i a + edgeFloor G z i j a))
    (H := fun i j z => ∑ a, (edgeWeight G i j z a + edgeWeight G j z i a + edgeWeight G z i j a))
    fun i j z ij iz jz => sum_le_sum fun a _ => weight_cycle h ij iz jz a
  rw [cyc (edgeFloor G),cyc (edgeWeight G)] at d
  have e : S (edgeFloor G) =
      2/9 * triangleSum G (fun i j _ => ∑ a, hubCount G i j a * (hubCount G i j a - 1)) +
        26/99 * triangleSum G (fun i j z => ∑ a, hubCount G i j a * A a z) := by
    rw [← triangle_scale,← triangle_scale,← triangle_add]
    simp only [S,edgeFloor,sum_add_distrib,← mul_sum]
  rw [e,triangle_hubs h] at d
  change _ ≤ 3 * triangleSum G (fun i j z => ∑ a, edgeWeight G i j z a) at d
  linarith only [a,b,d,hub_square h]

end Conway99.Correspondence
