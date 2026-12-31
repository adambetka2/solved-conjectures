module

public import Conway99.ResponseBlock

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {s : Finset (Face G)} {L M : Face G}

def Corners.variation (c : Corners G) (s : Finset (Face G)) (L M : Face G) :=
  c.volume s * c.turn (insert M s) L - c.volume (insert M s) * c.turn s L

theorem Corners.variation_eq (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (e : M ∉ s) (L : Face G) :
    (c.volume s - 2 * c.turn s M) * c.variation s L M =
      2 * c.volume (insert M s) * c.coupling s L M := by
  let r := c.volume s - 2 * c.turn s M
  have p := congrArg (fun N => r • N) (c.block_change e L L)
  dsimp only [r] at p
  rw [smul_add,smul_comm _ (2:ℤ),← Matrix.mul_smul,c.block_scale_flip h e,
    Matrix.mul_smul,c.block_pencil h] at p
  have k (t : Finset (Face G)) : c.block t L L = (-c.turn t L) • quarter := c.response_pair h t L
  rw [k,k] at p
  have d := congrArg (fun Z => Z 0 1) p
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,show quarter 0 1 = 1 from rfl,
    mul_one] at d
  rw [variation]
  linear_combination -d

lemma parity_twice {r d u v : ℤ} (a : Odd r) (b : Odd d) (e : r * u = 2 * d * v) :
    u % 4 = 2 ↔ Odd v := by
  have p : Even (r * u) := by
    rw [e,mul_assoc]
    exact even_two_mul _
  have g : Even u := (Int.even_mul.mp p).resolve_left (Int.not_even_iff_odd.mpr a)
  obtain ⟨w,rfl⟩ := g
  have k : r*w = d*v := by linarith
  have t : Odd w ↔ Odd v := by
    rw [← show Odd (r*w) ↔ Odd w from by simp [Int.odd_mul,a],k,Int.odd_mul]
    simp [b]
  rw [← t,Int.odd_iff]
  omega

theorem Corners.variation_link (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (e : M ∉ s) (n : L ≠ M) : c.variation s L M % 4 = 2 ↔ linked L M := by
  have a : Odd (c.volume s - 2 * c.turn s M) := by
    have d : Odd (c.volume s) := c.odd_det h s
    rw [Int.odd_iff] at d ⊢
    omega
  rw [parity_twice a (c.odd_det h _) (c.variation_eq h e L)]
  exact (c.detects h s L M n).2.2

lemma linked.ne (p : linked L M) : L ≠ M := by
  intro t
  subst M
  obtain ⟨a,x,u,_⟩ := p
  exact disjoint_left.mp a u u

theorem Corners.moves (c : Corners G) (h : G.IsSRGWith 99 14 1 2) : c.Moves := by
  intro s L M _ e u f
  have t (r : Finset (Face G)) : (c.turn r L : ℚ) ≠ 0 := by
    exact_mod_cast (show c.turn r L ≠ 0 from odd_nonzero (c.odd_pivot h r L))
  rw [rootRatio,rootRatio,div_eq_div_iff (t s) (t _)] at f
  have g : (c.turn s L - c.volume s) * c.turn (insert M s) L =
      (c.turn (insert M s) L - c.volume (insert M s)) * c.turn s L := by
    exact_mod_cast f
  have k : c.variation s L M = 0 := by rw [variation]; linarith
  have p := (c.variation_link h e u.ne).mpr u
  omega

end Conway99.Transport

