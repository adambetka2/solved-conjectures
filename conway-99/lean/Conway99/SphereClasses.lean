module

public import Conway99.SurfaceClasses

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b k : V} {K : Finset V}

local notation "𝔽" => ZMod 2
local notation "D" => bracket G
local notation "∂" => perimeter G
local notation "N" => _root_.SimpleGraph.neighborFinset G

def crossing (G : _root_.SimpleGraph V) (u v : V) : _root_.SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((G.Adj u a ∧ G.Adj v b) ∨ (G.Adj v a ∧ G.Adj u b))
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.elim (fun f => .inr ⟨f.2,f.1⟩) fun f => .inl ⟨f.2,f.1⟩⟩⟩
  loopless := ⟨fun a e => G.loopless.irrefl a e.1⟩

def Saturated (G : _root_.SimpleGraph V) (u v : V) (K : Finset V) : Prop :=
  ∀ a b, (crossing G u v).Adj a b → (a ∈ K ↔ b ∈ K)

def sphereSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (u v : V) (K : Finset V) :
    Matrix V V (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun Y := (∑ a ∈ G.neighborFinset u ∩ K, Y a v) + ∑ a ∈ G.neighborFinset v ∩ K, Y u a
  map_add' X Y := by
    simp only [Matrix.add_apply,sum_add_distrib]
    ring
  map_smul' r X := by
    simp only [Matrix.smul_apply,← Finset.smul_sum,← smul_add]
    rfl

lemma common_parity (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y) :
    ((Diagonal.common G x y).card : 𝔽) = if G.Adj x y then 1 else 0 := by
  by_cases e : G.Adj x y
  · rw [ite_eq_left e,Diagonal.one h e,Nat.cast_one]
  · rw [ite_eq_right e,Diagonal.two h (Diagonal.mem_across.mpr ⟨n,e⟩)]
    decide

lemma saturated_common (s : Saturated G u v K) (m : a ∈ N u ∩ K) (f : V → 𝔽) :
    ∑ w ∈ Diagonal.common G a v, f w = ∑ w ∈ N v ∩ K, if G.Adj a w then f w else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  have ua : G.Adj u a := by simpa using (mem_inter.mp m).1
  ext w
  rw [Diagonal.mem_common,mem_filter,mem_inter,_root_.SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨⟨f,(s a w ⟨e,.inl ⟨ua,f⟩⟩).mp (mem_inter.mp m).2⟩,e⟩
  · rintro ⟨⟨f,-⟩,e⟩
    exact ⟨e,f⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Saturated.swap (s : Saturated G u v K) : Saturated G v u K :=
  fun a b e => s a b ⟨e.1,e.2.symm⟩

lemma cross_load (h : G.IsSRGWith 99 14 1 2) (e : ¬ G.Adj u v)
    (s : Saturated G u v K) (g : V → 𝔽) (z : ∀ a, ¬ G.Adj v a → g a = 0) :
    (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then g w else 0) = ∑ a ∈ N u ∩ K, g a := by
  have left : (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then g w else 0) =
      ∑ w ∈ N v ∩ K, if G.Adj u w then g w else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun w m => ?_
    have vw : G.Adj v w := by simpa using (mem_inter.mp m).1
    have q : w ≠ u := fun i => e (i ▸ vw.symm)
    have c := saturated_common s.swap m fun _ => g w
    have l : ∑ a ∈ N u ∩ K, (if G.Adj a w then g w else 0) =
        ∑ a ∈ N u ∩ K, if G.Adj w a then g w else 0 :=
      sum_congr rfl fun a _ => by simp only [G.adj_comm a w]
    rw [l,← c,sum_const,nsmul_eq_mul,common_parity h q]
    simp only [G.adj_comm w u,ite_mul,one_mul,zero_mul]
  have right : ∑ a ∈ N u ∩ K, g a = ∑ w ∈ N v ∩ K, if G.Adj u w then g w else 0 := by
    rw [← sum_filter]
    symm
    refine sum_subset (fun w m => ?_) fun a m o => z a fun i => o ?_
    · have t := mem_filter.mp m
      exact mem_inter.mpr ⟨by simpa using t.2,(mem_inter.mp t.1).2⟩
    · have t := mem_inter.mp m
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨by simpa using i,t.2⟩,by simpa using t.1⟩
  rw [left,right]

theorem sphere_closed (h : G.IsSRGWith 99 14 1 2) {W : Matrix V V 𝔽} (p : W ∈ edgeChains G)
    (e : ¬ G.Adj u v) (s : Saturated G u v K) : sphereSum G u v K (∂ W) = 0 := by
  have t (x y : V) : ∂ W x y = W x y + ∑ w ∈ Diagonal.common G x y, (W x w + W w y) := by
    change W x y + D W x y = _
    rw [edge_bracket p]
  have one : ∑ a ∈ N u ∩ K, ∂ W a v = (∑ a ∈ N u ∩ K, W a v) +
      ∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W a w + W w v else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a m => by rw [t,saturated_common s m]
  have two : ∑ a ∈ N v ∩ K, ∂ W u a = (∑ a ∈ N v ∩ K, W u a) +
      ∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W u a + W a w else 0 := by
    rw [sum_comm,← sum_add_distrib]
    refine sum_congr rfl fun a m => ?_
    have c : Diagonal.common G u a = Diagonal.common G a u := inter_comm _ _
    rw [t,c,saturated_common s.swap m]
    congr 1
    exact sum_congr rfl fun w _ => by simp only [G.adj_comm a w]
  have a1 := cross_load h e s (fun w => W w v) fun a i => p.2 _ _ fun j => i j.symm
  have a2 := cross_load h (fun i => e i.symm) s.swap (fun w => W u w) fun a i => p.2 _ _ i
  have a3 : (∑ a ∈ N v ∩ K, ∑ w ∈ N u ∩ K, if G.Adj a w then W u w else 0) =
      ∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W u a else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun w _ => by simp only [G.adj_comm w a]
  rw [a3] at a2
  have b1 : (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W a w + W w v else 0) =
      (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W a w else 0) +
        ∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W w v else 0 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun w _ => by split <;> simp
  have b2 : (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W u a + W a w else 0) =
      (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W u a else 0) +
        ∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W a w else 0 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun w _ => by split <;> simp
  change (∑ a ∈ N u ∩ K, ∂ W a v) + ∑ a ∈ N v ∩ K, ∂ W u a = 0
  rw [one,two,b1,b2,a1,a2]
  linear_combination two_same (∑ a ∈ N u ∩ K, W a v) + two_same (∑ a ∈ N v ∩ K, W u a) +
    two_same (∑ a ∈ N u ∩ K, ∑ w ∈ N v ∩ K, if G.Adj a w then W a w else 0)

lemma sphere_total (Y : Matrix V V 𝔽) : sphereSum G u v univ Y = D Y u v := by
  change (∑ a ∈ N u ∩ univ, Y a v) + ∑ a ∈ N v ∩ univ, Y u a = _
  rw [inter_univ,inter_univ,bracket_value]

def sphereCocycles (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule (ZMod 2) (Matrix V V (ZMod 2)) where
  carrier := {Y | Y ∈ faceChains G ∧ ∀ u v K, u ≠ v → ¬ G.Adj u v → Saturated G u v K →
    sphereSum G u v K Y = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ _ _ _ _ => map_zero _⟩
  add_mem' := by
    rintro X Y ⟨a,b⟩ ⟨a',b'⟩
    exact ⟨add_mem a a',fun u v K n e s => by rw [map_add,b u v K n e s,b' u v K n e s,add_zero]⟩
  smul_mem' := by
    rintro r X ⟨a,b⟩
    exact ⟨Submodule.smul_mem _ r a,fun u v K n e s => by rw [map_smul,b u v K n e s,smul_zero]⟩

lemma face_edge (h : G.IsSRGWith 99 14 1 2) {Y : Matrix V V 𝔽} (p : Y ∈ faceChains G)
    (e : G.Adj x y) : D Y x y = 0 := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  have q : Y ∈ balancedPairs G := ⟨p.1,p.2.1,p.2.2.2⟩
  have split (x y z : V) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (f : V → 𝔽) :
      ∑ w ∈ N x, f w = f y + f z + ∑ w ∈ exterior G x y z, f w := by
    have m : y ∈ N x := by simpa using e
    have n : z ∈ (N x).erase y := mem_erase.mpr ⟨b.ne.symm,by simpa using a⟩
    rw [← add_sum_erase _ f m,← add_sum_erase _ f n,add_assoc]
    rfl
  have c : Y z y = Y x z := by
    rw [p.1 z y,p.1 x z]
    exact (p.2.2.1 y z x b a.symm e.symm)
  rw [bracket_value,split x y z e a b,split y x z e.symm b a,exterior_exchange h q e a b,
    p.2.1 x,p.2.1 y,c]
  linear_combination two_same (Y x z) + two_same (∑ v ∈ exterior G y x z, Y x v)

lemma sphere_second (h : G.IsSRGWith 99 14 1 2) : sphereCocycles G ≤ secondCocycles G := by
  rintro Y ⟨p,q⟩
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  ext x y
  rw [Matrix.zero_apply]
  by_cases n : x = y
  · subst y
    rw [bracket_value]
    have l : ∑ w ∈ N x, Y w x = ∑ w ∈ N x, Y x w := sum_congr rfl fun w _ => p.1 w x
    rw [l,two_same]
  by_cases e : G.Adj x y
  · exact face_edge h p e
  rw [← sphere_total]
  exact q x y univ n e fun _ _ _ => by simp

theorem perimeters_sphere (h : G.IsSRGWith 99 14 1 2) :
    (edgeChains G).map (perimeter G) ≤ sphereCocycles G := by
  rintro _ ⟨W,p,rfl⟩
  exact ⟨perimeter_face h p,fun u v K _ e s => sphere_closed h p e s⟩

end Conway99.Correspondence
