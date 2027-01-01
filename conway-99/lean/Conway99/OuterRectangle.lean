module

public import Conway99.OuterPins

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Rigidity Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T E F : Finset V} {X : Matrix V V ℚ} {i j u v : V}
  {P : Submodule ℚ (Matrix V V ℚ)}

def outerContacts (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (x : V) :=
  siteModes (LinearMap.ker ((LinearMap.funLeft ℚ ℚ
    (Subtype.val : ↥(triangleFringe G T) → V)).comp (G.adjMatrix ℚ).mulVecLin))
    (squareSites G (outerPoints G T) x)

noncomputable def outerContactCost (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) := (∑ i ∈ outerPoints G T, finrank ℚ (outerContacts G T i)) / 4

noncomputable def outerRectangleCost (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (P : Submodule ℚ (Matrix V V ℚ)) :=
  finrank ℚ (P.map (readColumns (triangleFringe G T))) + outerContactCost G T

def OuterRectangleBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T F : Finset V, ∀ P : Submodule ℚ (Matrix V V ℚ),
      P ≤ outerPrincipal G T F → finrank ℚ P ≤ outerRectangleCost G T P

lemma outer_support_square (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ squareDual G) (r : ∀ i ∉ outerPoints G T, ∀ j, X i j = 0)
    (a : X i j ≠ 0) : ∃ u v, circuit G i u j v ∧ X i j = X u v ∧
      i ∈ outerPoints G T ∧ j ∈ outerPoints G T ∧ u ∈ outerPoints G T ∧ v ∈ outerPoints G T := by
  obtain ⟨s,d,e,f,_⟩ := (dual_iff h).mp p
  have n : i ≠ j := by rintro rfl; exact a (d _)
  obtain ⟨u,v,c⟩ := circuit_of_across h (mem_across.mpr ⟨n,fun b => a (e b)⟩)
  have w : X u v ≠ 0 := fun b => a ((f c).trans b)
  exact ⟨u,v,c,f c,by_contra (fun m => a (r _ m _)),by_contra (fun m => a
    ((s.apply j i).trans (r _ m _))),by_contra (fun m => w (r _ m _)),
      by_contra (fun m => w ((s.apply v u).trans (r _ m _)))⟩

lemma outer_contact_column (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ squareDual G) (r : ∀ i ∉ outerPoints G T, ∀ j, X i j = 0) (i : V) :
    X.col i ∈ outerContacts G T i := by
  obtain ⟨s,_,_,_,e⟩ := (dual_iff h).mp p
  refine ⟨LinearMap.mem_ker.mpr ?_,?_⟩
  · funext j
    change (G.adjMatrix ℚ * X) j.val i = 0
    rw [e,Matrix.mul_apply]
    have m : j.val ∉ outerPoints G T := fun a => disjoint_left.mp outer_disjoint a j.property
    simp [r _ m]
  intro j n
  change X j i = 0
  by_contra a
  obtain ⟨u,v,c,_,b,d,f,g⟩ := outer_support_square h p r a
  exact n (mem_filter.mpr ⟨b,d,v,g,u,f,c.rot.rot⟩)

lemma outer_four_readings (h : G.IsSRGWith 99 14 1 2)
    (p : P ≤ squareDual G) (r : ∀ X ∈ P, ∀ i ∉ outerPoints G T, ∀ j, X i j = 0) :
    4 * finrank ℚ P ≤ ∑ i ∈ outerPoints G T, finrank ℚ (P.map (pairCutColumn i)) := by
  induction n : finrank ℚ P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases z : P = ⊥
    · rw [← n,z,finrank_bot,mul_zero]; exact Nat.zero_le _
    obtain ⟨X,m,t⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    obtain ⟨i,j,a⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra! e
      exact t (Matrix.ext e)
    obtain ⟨u,v,c,_,b,d,f,g⟩ := outer_support_square h (p m) (r _ m) a
    let L := (LinearMap.proj i : (V → ℚ) →ₗ[ℚ] ℚ).comp (pairCutColumn j)
    let Q := P ⊓ LinearMap.ker L
    have l : Q ≤ P := inf_le_left
    have e : Q < P := lt_of_le_not_ge l (fun s => a (s m).2)
    have k := Submodule.finrank_lt_finrank_of_lt e
    have w := restrict_rank P L
    have o := (P.map L).finrank_le
    rw [finrank_self] at o
    change _ + finrank ℚ Q = _ at w
    have q := ih (finrank ℚ Q) (by omega) (l.trans p) (fun Y y => r Y (l y)) rfl
    let D : Finset V := {i,j,u,v}
    have size : D.card = 4 := by
      unfold D
      simp [c.1,c.2.1,c.2.2.1.ne,c.2.2.2.2.2.ne.symm,c.2.2.2.1.ne.symm,c.2.2.2.2.1.ne]
    have sub : D ⊆ outerPoints G T := by
      intro x hx
      simp only [D,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    have extra (x : V) (hx : x ∈ D) : Q.map (pairCutColumn x) < P.map (pairCutColumn x) := by
      refine lt_of_le_not_ge (Submodule.map_mono l) fun le => ?_
      obtain ⟨Y,y,s⟩ := le (Submodule.mem_map.mpr ⟨X,m,rfl⟩)
      have eq (b : V) : Y b x = X b x := congrFun s b
      have z : Y i j = 0 := y.2
      obtain ⟨sx,_,_,tx,_⟩ := (dual_iff h).mp (p m)
      obtain ⟨sy,_,_,ty,_⟩ := (dual_iff h).mp (p y.1)
      simp only [D,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact a (by rw [← sx.apply,← eq,sy.apply,z])
      · exact a ((eq i).symm.trans z)
      · exact a (by rw [tx c,← sx.apply,← eq,sy.apply,← ty c,z])
      exact a (by rw [tx c,← eq,← ty c,z])
    have total := sum_le_sum (s := outerPoints G T) fun x _ =>
      show finrank ℚ (Q.map (pairCutColumn x)) + (if x ∈ D then 1 else 0) ≤
          finrank ℚ (P.map (pairCutColumn x)) from by
        split
        · exact Submodule.finrank_lt_finrank_of_lt (extra x ‹_›)
        rw [add_zero]
        exact Submodule.finrank_mono (Submodule.map_mono l)
    rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub,size] at total
    omega

theorem outer_rectangle_bound : OuterRectangleBound := by
  intro V _ _ G _ h T F P p
  let Q := P ⊓ LinearMap.ker (readColumns (triangleFringe G T))
  have a : Q ≤ squareDual G := fun _ q => (p q.1).1.1.1
  have b (X) (q : X ∈ Q) (i) (mi : i ∉ outerPoints G T) (j) : X i j = 0 := by
    have s := ((dual_iff h).mp (a q)).1
    rw [← s.apply i j]
    by_cases m : i ∈ T
    · exact (p q.1).2.1 i m j
    have w : i ∈ triangleFringe G T := by
      by_contra f
      exact mi (outer_mem.mpr ⟨m,fun x e ix => f (fringe_mem.mpr ⟨m,x,e,ix⟩)⟩)
    exact congrFun (congrFun (LinearMap.mem_ker.mp q.2) j) ⟨i,w⟩
  have k := outer_four_readings h a b
  have r (i : V) : Q.map (pairCutColumn i) ≤ outerContacts G T i := by
    rintro _ ⟨X,q,rfl⟩
    exact outer_contact_column h (a q) (b X q) i
  have c := k.trans (sum_le_sum fun i _ => Submodule.finrank_mono (r i))
  have d := restrict_rank P (readColumns (triangleFringe G T))
  change _ + finrank ℚ Q = _ at d
  unfold outerRectangleCost outerContactCost
  omega

theorem outer_rectangle_one (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) :
    finrank ℚ (outerTest G T E F) ≤ 486 + ((outerAllowed G T u).card - 1) +
      outerRectangleCost G T (outerPin (outerPrincipal G T F) u) :=
  (outer_one_cost h t s w).trans (Nat.add_le_add_left (outer_rectangle_bound h T F _ inf_le_left) _)

theorem outer_rectangle_two (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) (q : v ∈ triangleFringe G T)
    (e : G.Adj u v) :
    finrank ℚ (outerTest G T E F) ≤ 486 + ((outerAllowed G T u).card - 1) +
      ((outerNext G T u v).card - 1) +
      outerRectangleCost G T (outerPin (outerPin (outerPrincipal G T F) u) v) :=
  (outer_two_cost h t s w q e).trans
    (Nat.add_le_add_left (outer_rectangle_bound h T F (outerPin (outerPin (outerPrincipal G T F) u) v)
      (fun _ x => x.1.1)) _)

theorem outer_rectangle_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T)
    (k : (outerAllowed G T u).card ≤ 47) :
    let n := outerRectangleCost G T (outerPin (outerPrincipal G T F) u)
    (n ≤ 17 → finrank ℚ (outerTest G T E F) < 550 ∧ finrank ℚ (squareSpace G) < 550) ∧
    (n ≤ 67 → finrank ℚ (outerTest G T E F) < 600 ∧ finrank ℚ (squareSpace G) < 600) := by
  dsimp only
  have a := outer_rectangle_one h t s w
  have b := (outer_test_bound h T E F t s).2
  omega

theorem outer_rectangle_pair (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (s : OuterSamples G T E F) (w : u ∈ triangleFringe G T) (q : v ∈ triangleFringe G T)
    (e : G.Adj u v)
    (k : ((outerAllowed G T u).card - 1) + ((outerNext G T u v).card - 1) ≤ 85)
    (n : outerRectangleCost G T (outerPin (outerPin (outerPrincipal G T F) u) v) ≤ 28) :
    finrank ℚ (outerTest G T E F) < 600 ∧ finrank ℚ (squareSpace G) < 600 := by
  have a := outer_rectangle_two h t s w q e
  have b := (outer_test_bound h T E F t s).2
  omega

end Conway99.Correspondence
