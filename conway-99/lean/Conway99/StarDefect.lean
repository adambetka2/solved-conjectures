module

public import Conway99.StarLoads

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y u v i j k c : V}

local notation "A" => G.adjMatrix ℚ
local notation "ℓ" => loads V
local notation "d" => impulse x y u v

def cornerSide (x y u v i : V) : Prop := i = x ∨ i = y ∨ i = u ∨ i = v

instance : DecidablePred (cornerSide x y u v) := fun i => by unfold cornerSide; infer_instance

lemma corner_zero (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (c : cornerSide x y u v i) :
    markDefect G x u y v i = 0 := by
  have t := (defect_bound h w i).1
  have ⟨xy,uv,xu,uy,yv,vx⟩ := w
  have n : ℓ d i ≠ 0 := by
    rw [impulse_mark]
    rcases c with rfl|rfl|rfl|rfl
    · simp [xy,xu.ne,vx.ne.symm]
    · simp [xy.symm,uy.ne.symm,yv.ne]
    · simp [uv,xu.ne.symm,uy.ne]
    · simp [uv.symm,vx.ne,yv.ne.symm]
  exact (mul_eq_zero.mp t).resolve_right n

inductive MarkKind (s r m n n' : ℚ) : Prop
  | far (a : s = 0) (b : r = 0) (z : ∃ t : ℤ, m = t)
  | left (a : s = 1) (b : r = 0) (c : m = -n') (e : n' = 0 ∨ n' = 1)
  | right (a : s = 0) (b : r = 1) (c : m = n) (e : n = 0 ∨ n = 1)
  | both (a : s = 1) (b : r = 1) (c : m = 0)

lemma single_range (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (iu : i ≠ u) (iv : i ≠ v)
    (nu : ¬ G.Adj i u) (ix : G.Adj i x) :
    tripleWalk G u v i = 0 ∨ tripleWalk G u v i = 1 := by
  obtain ⟨k,q⟩ := fourth h iu nu ix w.2.2.1
  obtain ⟨c,ic,kc⟩ := Diagonal.triangle h q.2.2.2.2.2.symm
  rw [triple_single h w iv q ic kc]
  by_cases e : G.Adj c v
  · exact Or.inr (by simp [e])
  · exact Or.inl (by simp [e])

lemma mark_kind (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) (c : ¬ cornerSide x y u v i) :
    MarkKind (A i x + A i y) (A i u + A i v) (markDefect G x u y v i) (tripleWalk G x y i)
      (tripleWalk G u v i) := by
  simp only [cornerSide,not_or] at c
  obtain ⟨c1,c2,c3,c4⟩ := c
  have t : markDefect G x u y v i = tripleWalk G x y i - tripleWalk G u v i := by
    rw [markDefect,impulse_mark,ite_eq_right c1,ite_eq_right c2,ite_eq_right c3,ite_eq_right c4]
    ring
  have both1 : ¬ (G.Adj i x ∧ G.Adj i y) := fun e => by
    have o : i ∈ Diagonal.common G x y := Diagonal.mem_common.mpr ⟨e.1.symm,e.2.symm⟩
    rw [w.parents h,mem_insert,mem_singleton] at o
    exact o.elim c3 c4
  have both2 : ¬ (G.Adj i u ∧ G.Adj i v) := fun e => by
    have o : i ∈ Diagonal.common G u v := Diagonal.mem_common.mpr ⟨e.1.symm,e.2.symm⟩
    rw [w.rot.parents h,mem_insert,mem_singleton] at o
    exact o.elim c2 c1
  have z1 (e : G.Adj i x ∨ G.Adj i y) : tripleWalk G x y i = 0 := e.elim (triple_near h w)
    fun e => by rw [← triple_swap]; exact triple_near h w.rot.rot e
  have z2 (e : G.Adj i u ∨ G.Adj i v) : tripleWalk G u v i = 0 := e.elim (triple_near h w.rot)
    fun e => by rw [← triple_swap]; exact triple_near h w.rot.rot.rot e
  by_cases s : G.Adj i x ∨ G.Adj i y
  · have a : A i x + A i y = 1 := by
      rcases s with e|e
      · have n : ¬ G.Adj i y := fun f => both1 ⟨e,f⟩
        simp [e,n]
      · have n : ¬ G.Adj i x := fun f => both1 ⟨f,e⟩
        simp [e,n]
    by_cases r : G.Adj i u ∨ G.Adj i v
    · have b : A i u + A i v = 1 := by
        rcases r with e|e
        · have n : ¬ G.Adj i v := fun f => both2 ⟨e,f⟩
          simp [e,n]
        · have n : ¬ G.Adj i u := fun f => both2 ⟨f,e⟩
          simp [e,n]
      exact .both a b (by rw [t,z1 s,z2 r,sub_zero])
    · have nu : ¬ G.Adj i u := fun e => r (Or.inl e)
      have nv : ¬ G.Adj i v := fun e => r (Or.inr e)
      refine .left a (by simp [nu,nv]) (by rw [t,z1 s]; ring) ?_
      rcases s with e|e
      · exact single_range h w c3 c4 nu e
      · rw [← triple_swap]
        exact single_range h w.rot.rot c4 c3 nv e
  · have nx : ¬ G.Adj i x := fun e => s (Or.inl e)
    have ny : ¬ G.Adj i y := fun e => s (Or.inr e)
    have a : A i x + A i y = 0 := by simp [nx,ny]
    by_cases r : G.Adj i u ∨ G.Adj i v
    · have b : A i u + A i v = 1 := by
        rcases r with e|e
        · have n : ¬ G.Adj i v := fun f => both2 ⟨e,f⟩
          simp [e,n]
        · have n : ¬ G.Adj i u := fun f => both2 ⟨f,e⟩
          simp [e,n]
      refine .right a b (by rw [t,z2 r,sub_zero]) ?_
      rcases r with e|e
      · rw [← triple_swap]
        exact single_range h w.rot c2 c1 ny e
      · exact single_range h w.rot.rot.rot c1 c2 nx e
    · have nu : ¬ G.Adj i u := fun e => r (Or.inl e)
      have nv : ¬ G.Adj i v := fun e => r (Or.inr e)
      obtain ⟨n,p⟩ := triple_integer (G := G) x y i
      obtain ⟨m,q⟩ := triple_integer (G := G) u v i
      exact .far a (by simp [nu,nv]) ⟨n-m,by rw [t,p,q]; push_cast; ring⟩

lemma signed_square (n : ℤ) : 0 ≤ (n : ℚ) ^ 2 + n * |(n : ℚ)| ∧ 0 ≤ (n : ℚ) ^ 2 - n * |(n : ℚ)| ∧
    2 * (n : ℚ) ≤ (n : ℚ) ^ 2 + n * |(n : ℚ)| ∧ -(2 * (n : ℚ)) ≤ (n : ℚ) ^ 2 - n * |(n : ℚ)| := by
  rcases lt_trichotomy n 0 with o|rfl|o
  · have l : (n : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt o
    rw [abs_of_nonpos (by linarith only [l])]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [l]
  · norm_num
  · have l : (1 : ℚ) ≤ n := by exact_mod_cast o
    rw [abs_of_nonneg (by linarith only [l])]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [l]

lemma pair_cost {s r m n n' s' r' m' p p' : ℚ} (a : MarkKind s r m n n')
    (b : MarkKind s' r' m' p p') (n0 : 0 ≤ n) (n1 : 0 ≤ n') (p0 : 0 ≤ p) (p1 : 0 ≤ p') :
    0 ≤ 2 * (m * m') + (if s = 0 ∧ r = 0 then m ^ 2 + m * |m| * (s' - r') else 0) +
      (if s' = 0 ∧ r' = 0 then m' ^ 2 + m' * |m'| * (s - r) else 0) +
        2 * (s * r' * (n' * p)) + 2 * (s' * r * (p' * n)) := by
  rcases a with ⟨rfl,rfl,t,rfl⟩|⟨rfl,rfl,rfl,e⟩|⟨rfl,rfl,rfl,e⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases b with ⟨rfl,rfl,t',rfl⟩|⟨rfl,rfl,rfl,e'⟩|⟨rfl,rfl,rfl,e'⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  all_goals first
    | nlinarith only [mul_nonneg n1 p0,mul_nonneg p1 n0,mul_nonneg n1 p1,mul_nonneg n0 p0]
    | nlinarith only [sq_nonneg ((t : ℚ) + t')]
    | exact sq_nonneg _
    | (obtain ⟨q1,q2,q3,q4⟩ := signed_square t
       rcases e' with rfl|rfl <;> linarith only [q1,q2,q3,q4])
    | (obtain ⟨q1,q2,q3,q4⟩ := signed_square t'
       rcases e with rfl|rfl <;> linarith only [q1,q2,q3,q4])

end Conway99.Correspondence
