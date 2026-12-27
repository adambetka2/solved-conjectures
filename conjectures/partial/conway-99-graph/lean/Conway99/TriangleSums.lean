module

public import Conway99.TrianglePairs
public import Conway99.RootBound

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def triangleVector (G : SimpleGraph V) [DecidableRel G.Adj] (L : Triangle G) (v : V) : ℤ :=
  profile G v L

theorem triangleVector_eigen (hG : IsConway99 G) (L : Triangle G) :
    IsEigenvector G (triangleVector G L) := by
  intro v
  have h := congrFun (congrFun (adj_mul_profile hG) v) L
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

theorem triangleVector_mod (L : Triangle G) (v : V) : (3 : ℤ) ∣ triangleVector G L v - 1 := by
  unfold triangleVector profile
  rw [Matrix.of_apply, add_sub_cancel_left]
  exact Dvd.intro _ rfl

theorem sum_triangleVector_mul (hG : IsConway99 G) (L M : Triangle G) :
    ∑ v, triangleVector G L v * triangleVector G M v = 63 * triangleGram G L M := by
  have h := congrFun (congrFun (profile_gram hG) L) M
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [← h]
  rfl

theorem gram_disjoint (L M : Triangle G) (hd : Disjoint L.1 M.1) :
    triangleGram G L M = 1 - (crossEdges G L.1 M.1 : ℤ) := by
  have h2 : (L.1 ∩ M.1).card = 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
  simp only [triangleGram, Matrix.of_apply, h2]
  push_cast
  ring

theorem sum_sq_pair (hG : IsConway99 G) (L M : Triangle G) (hd : Disjoint L.1 M.1)
    (hc : crossEdges G L.1 M.1 = 3) :
    ∑ v, (triangleVector G L v + triangleVector G M v) ^ 2 = 252 := by
  have e : ∀ v, (triangleVector G L v + triangleVector G M v) ^ 2 =
      triangleVector G L v * triangleVector G L v +
        2 * (triangleVector G L v * triangleVector G M v) +
        triangleVector G M v * triangleVector G M v := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_triangleVector_mul hG, sum_triangleVector_mul hG,
    sum_triangleVector_mul hG, gram_self, gram_self, gram_disjoint L M hd, hc]
  norm_num

def tripleVector (G : SimpleGraph V) [DecidableRel G.Adj] (L M K : Triangle G) (v : V) : ℤ :=
  triangleVector G L v + triangleVector G M v + triangleVector G K v

theorem tripleVector_eigen (hG : IsConway99 G) (L M K : Triangle G) :
    IsEigenvector G (tripleVector G L M K) := by
  intro v
  have h1 := triangleVector_eigen hG L v
  have h2 := triangleVector_eigen hG M v
  have h3 := triangleVector_eigen hG K v
  have e : neighborSum G (tripleVector G L M K) v =
      neighborSum G (triangleVector G L) v + neighborSum G (triangleVector G M) v +
        neighborSum G (triangleVector G K) v := by
    unfold neighborSum tripleVector
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e, h1, h2, h3]
  unfold tripleVector
  ring

theorem tripleVector_mod (L M K : Triangle G) (u v : V) :
    (3 : ℤ) ∣ tripleVector G L M K u - tripleVector G L M K v := by
  obtain ⟨a, ha⟩ := triangleVector_mod L u
  obtain ⟨b, hb⟩ := triangleVector_mod M u
  obtain ⟨c, hc⟩ := triangleVector_mod K u
  obtain ⟨a', ha'⟩ := triangleVector_mod L v
  obtain ⟨b', hb'⟩ := triangleVector_mod M v
  obtain ⟨c', hc'⟩ := triangleVector_mod K v
  refine ⟨a + b + c - a' - b' - c', ?_⟩
  unfold tripleVector
  linarith

theorem tripleVector_dvd (L M K : Triangle G) (v : V) : (3 : ℤ) ∣ tripleVector G L M K v := by
  obtain ⟨a, ha⟩ := triangleVector_mod L v
  obtain ⟨b, hb⟩ := triangleVector_mod M v
  obtain ⟨c, hc⟩ := triangleVector_mod K v
  refine ⟨a + b + c + 1, ?_⟩
  unfold tripleVector
  linarith

theorem sum_tripleVector_mul (hG : IsConway99 G) (L M K L' M' K' : Triangle G) :
    ∑ v, tripleVector G L M K v * tripleVector G L' M' K' v =
      63 * (triangleGram G L L' + triangleGram G L M' + triangleGram G L K' +
        triangleGram G M L' + triangleGram G M M' + triangleGram G M K' +
        triangleGram G K L' + triangleGram G K M' + triangleGram G K K') := by
  have e : ∀ v, tripleVector G L M K v * tripleVector G L' M' K' v =
      triangleVector G L v * triangleVector G L' v + triangleVector G L v * triangleVector G M' v +
        triangleVector G L v * triangleVector G K' v +
        triangleVector G M v * triangleVector G L' v + triangleVector G M v * triangleVector G M' v +
        triangleVector G M v * triangleVector G K' v +
        triangleVector G K v * triangleVector G L' v + triangleVector G K v * triangleVector G M' v +
        triangleVector G K v * triangleVector G K' v := fun v => by
    unfold tripleVector
    ring
  rw [Finset.sum_congr rfl fun v _ => e v]
  simp only [Finset.sum_add_distrib, sum_triangleVector_mul hG]
  ring

theorem sum_sq_tripleVector (hG : IsConway99 G) (L M K : Triangle G) :
    ∑ v, tripleVector G L M K v ^ 2 =
      63 * (12 + 2 * (triangleGram G L M + triangleGram G M K + triangleGram G L K)) := by
  have e : ∀ v, tripleVector G L M K v ^ 2 =
      tripleVector G L M K v * tripleVector G L M K v := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => e v, sum_tripleVector_mul hG, gram_self, gram_self,
    gram_self, gram_comm M L, gram_comm K L, gram_comm K M]
  ring

theorem tripleVector_grid (hG : IsConway99 G) (L M K : Triangle G) (dLM : Disjoint L.1 M.1)
    (dMK : Disjoint M.1 K.1) (dLK : Disjoint L.1 K.1) (cLM : crossEdges G L.1 M.1 = 3)
    (cMK : crossEdges G M.1 K.1 = 3) (cLK : crossEdges G L.1 K.1 = 3) (v : V) :
    triangleVector G L v + triangleVector G M v + triangleVector G K v = 0 := by
  have h := sum_sq_tripleVector hG L M K
  rw [gram_disjoint L M dLM, gram_disjoint M K dMK, gram_disjoint L K dLK, cLM, cMK, cLK] at h
  norm_num at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg (tripleVector G L M K w)).mp h
    v (Finset.mem_univ v)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

structure RootTriple (G : SimpleGraph V) [DecidableRel G.Adj] (L M K : Triangle G) : Prop where
  dLM : Disjoint L.1 M.1
  dMK : Disjoint M.1 K.1
  dLK : Disjoint L.1 K.1
  cLM : crossEdges G L.1 M.1 = 3
  cMK : crossEdges G M.1 K.1 = 3
  cLK : crossEdges G L.1 K.1 = 2

theorem RootTriple.norm (hG : IsConway99 G) {L M K : Triangle G} (h : RootTriple G L M K) :
    ∑ v, tripleVector G L M K v ^ 2 = 126 := by
  rw [sum_sq_tripleVector hG, gram_disjoint L M h.dLM, gram_disjoint M K h.dMK,
    gram_disjoint L K h.dLK, h.cLM, h.cMK, h.cLK]
  norm_num

theorem RootTriple.orthogonal (hG : IsConway99 G) {L M K L' M' K' : Triangle G}
    (h : RootTriple G L M K) (h' : RootTriple G L' M' K') :
    ∑ v, tripleVector G L M K v * tripleVector G L' M' K' v = 0 ∨
      tripleVector G L M K = tripleVector G L' M' K' ∨
      tripleVector G L M K = -tripleVector G L' M' K' :=
  lattice_roots_orthogonal hG (tripleVector_eigen hG L M K) (tripleVector_eigen hG L' M' K')
    (tripleVector_mod L M K) (tripleVector_mod L' M' K') (h.norm hG) (h'.norm hG)
    ⟨_, sum_tripleVector_mul hG L M K L' M' K'⟩

theorem no_four_root_triples (hG : IsConway99 G) (L M K : Fin 4 → Triangle G)
    (h : ∀ i, RootTriple G (L i) (M i) (K i)) :
    ∃ i j, i ≠ j ∧ (tripleVector G (L i) (M i) (K i) = tripleVector G (L j) (M j) (K j) ∨
      tripleVector G (L i) (M i) (K i) = -tripleVector G (L j) (M j) (K j)) := by
  by_contra hcon
  push Not at hcon
  exact no_four_lattice_roots hG (fun i => tripleVector G (L i) (M i) (K i))
    (fun i => tripleVector_eigen hG (L i) (M i) (K i))
    (fun i => tripleVector_mod (L i) (M i) (K i)) (fun i => (h i).norm hG)
    (fun i j => ⟨_, sum_tripleVector_mul hG (L i) (M i) (K i) (L j) (M j) (K j)⟩)
    (fun i j hij => hcon i j hij)

theorem sum_sq_add_sub (hG : IsConway99 G) (L M K : Triangle G) :
    ∑ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v) ^ 2 =
      63 * (12 + 2 * triangleGram G L M - 2 * triangleGram G L K - 2 * triangleGram G M K) := by
  have e : ∀ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v) ^ 2 =
      triangleVector G L v * triangleVector G L v + triangleVector G M v * triangleVector G M v +
        triangleVector G K v * triangleVector G K v +
        2 * (triangleVector G L v * triangleVector G M v) -
        2 * (triangleVector G L v * triangleVector G K v) -
        2 * (triangleVector G M v * triangleVector G K v) := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => e v]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_triangleVector_mul hG, gram_self]
  ring

theorem sum_sq_prism_far (hG : IsConway99 G) (L M K : Triangle G) (dLM : Disjoint L.1 M.1)
    (dLK : Disjoint L.1 K.1) (dMK : Disjoint M.1 K.1) (cLM : crossEdges G L.1 M.1 = 3)
    (cLK : crossEdges G L.1 K.1 = 0) (cMK : crossEdges G M.1 K.1 = 0) :
    ∑ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v) ^ 2 = 252 := by
  rw [sum_sq_add_sub hG, gram_disjoint L M dLM, gram_disjoint L K dLK, gram_disjoint M K dMK,
    cLM, cLK, cMK]
  norm_num

theorem sum_sq_two_pairs (hG : IsConway99 G) (L M K J : Triangle G) :
    ∑ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v -
        triangleVector G J v) ^ 2 =
      63 * (16 + 2 * triangleGram G L M + 2 * triangleGram G K J - 2 * triangleGram G L K -
        2 * triangleGram G L J - 2 * triangleGram G M K - 2 * triangleGram G M J) := by
  have e : ∀ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v -
        triangleVector G J v) ^ 2 =
      triangleVector G L v * triangleVector G L v + triangleVector G M v * triangleVector G M v +
        triangleVector G K v * triangleVector G K v + triangleVector G J v * triangleVector G J v +
        2 * (triangleVector G L v * triangleVector G M v) +
        2 * (triangleVector G K v * triangleVector G J v) -
        2 * (triangleVector G L v * triangleVector G K v) -
        2 * (triangleVector G L v * triangleVector G J v) -
        2 * (triangleVector G M v * triangleVector G K v) -
        2 * (triangleVector G M v * triangleVector G J v) := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => e v]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_triangleVector_mul hG, gram_self]
  ring

theorem sum_sq_far_pairs (hG : IsConway99 G) (L M K J : Triangle G) (dLM : Disjoint L.1 M.1)
    (dKJ : Disjoint K.1 J.1) (dLK : Disjoint L.1 K.1) (dLJ : Disjoint L.1 J.1)
    (dMK : Disjoint M.1 K.1) (dMJ : Disjoint M.1 J.1) (cLM : crossEdges G L.1 M.1 = 2)
    (cKJ : crossEdges G K.1 J.1 = 2) (cLK : crossEdges G L.1 K.1 = 0)
    (cLJ : crossEdges G L.1 J.1 = 0) (cMK : crossEdges G M.1 K.1 = 0)
    (cMJ : crossEdges G M.1 J.1 = 0) :
    ∑ v, (triangleVector G L v + triangleVector G M v - triangleVector G K v -
        triangleVector G J v) ^ 2 = 252 := by
  rw [sum_sq_two_pairs hG, gram_disjoint L M dLM, gram_disjoint K J dKJ, gram_disjoint L K dLK,
    gram_disjoint L J dLJ, gram_disjoint M K dMK, gram_disjoint M J dMJ, cLM, cKJ, cLK, cLJ, cMK,
    cMJ]
  norm_num


theorem far_prisms_eq (hG : IsConway99 G) (L M K J : Triangle G) (dLM : Disjoint L.1 M.1)
    (dKJ : Disjoint K.1 J.1) (dLK : Disjoint L.1 K.1) (dLJ : Disjoint L.1 J.1)
    (dMK : Disjoint M.1 K.1) (dMJ : Disjoint M.1 J.1) (cLM : crossEdges G L.1 M.1 = 3)
    (cKJ : crossEdges G K.1 J.1 = 3) (cLK : crossEdges G L.1 K.1 = 0)
    (cLJ : crossEdges G L.1 J.1 = 0) (cMK : crossEdges G M.1 K.1 = 0)
    (cMJ : crossEdges G M.1 J.1 = 0) (v : V) :
    triangleVector G L v + triangleVector G M v = triangleVector G K v + triangleVector G J v := by
  have h := sum_sq_two_pairs hG L M K J
  rw [gram_disjoint L M dLM, gram_disjoint K J dKJ, gram_disjoint L K dLK,
    gram_disjoint L J dLJ, gram_disjoint M K dMK, gram_disjoint M J dMJ, cLM, cKJ, cLK, cLJ, cMK,
    cMJ] at h
  norm_num at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg
    (triangleVector G L w + triangleVector G M w - triangleVector G K w -
      triangleVector G J w)).mp h v (Finset.mem_univ v)
  have h0 := pow_eq_zero_iff two_ne_zero |>.mp hz
  linarith

theorem far_prisms_neighbors (hG : IsConway99 G) (L M K J : Triangle G) (dLM : Disjoint L.1 M.1)
    (dKJ : Disjoint K.1 J.1) (dLK : Disjoint L.1 K.1) (dLJ : Disjoint L.1 J.1)
    (dMK : Disjoint M.1 K.1) (dMJ : Disjoint M.1 J.1) (cLM : crossEdges G L.1 M.1 = 3)
    (cKJ : crossEdges G K.1 J.1 = 3) (cLK : crossEdges G L.1 K.1 = 0)
    (cLJ : crossEdges G L.1 J.1 = 0) (cMK : crossEdges G M.1 K.1 = 0)
    (cMJ : crossEdges G M.1 J.1 = 0) (v : V) (hL : v ∉ L.1) (hM : v ∉ M.1) (hK : v ∉ K.1)
    (hJ : v ∉ J.1) :
    neighborsIn G v L.1 + neighborsIn G v M.1 = neighborsIn G v K.1 + neighborsIn G v J.1 := by
  have h := far_prisms_eq hG L M K J dLM dKJ dLK dLJ dMK dMJ cLM cKJ cLK cLJ cMK cMJ v
  simp only [triangleVector, profile, Matrix.of_apply, hL, hM, hK, hJ, ite_false] at h
  omega

theorem star_edges (hG : IsConway99 G) (M : Triangle G) {p : ℕ} (L : Fin p → Triangle G)
    (hd : ∀ i, Disjoint M.1 (L i).1) (hc : ∀ i, crossEdges G M.1 (L i).1 = 3)
    (hdd : ∀ i j, i ≠ j → Disjoint (L i).1 (L j).1) :
    ∑ i, ∑ j, (if i = j then 0 else crossEdges G (L i).1 (L j).1) ≤ 3 * p := by
  have hM : ∀ i, triangleGram G M (L i) = -2 := by
    intro i
    rw [gram_disjoint M (L i) (hd i), hc i]
    norm_num
  have hS : ∀ i j, triangleGram G (L i) (L j) =
      1 + (if i = j then (3 : ℤ) else 0) -
        (if i = j then (0 : ℤ) else (crossEdges G (L i).1 (L j).1 : ℤ)) := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [gram_self]
      simp
    · simp only [h, ↓reduceIte]
      rw [gram_disjoint _ _ (hdd i j h)]
      ring
  have e : ∀ v, ((p : ℤ) * triangleVector G M v + 2 * ∑ i, triangleVector G (L i) v) ^ 2 =
      (p : ℤ) ^ 2 * (triangleVector G M v * triangleVector G M v) +
        4 * (p : ℤ) * ∑ i, triangleVector G M v * triangleVector G (L i) v +
        4 * ∑ i, ∑ j, triangleVector G (L i) v * triangleVector G (L j) v := by
    intro v
    rw [← Finset.mul_sum, ← Finset.sum_mul_sum]
    ring
  have a1 : ∑ v, triangleVector G M v * triangleVector G M v = 63 * 4 := by
    rw [sum_triangleVector_mul hG, gram_self]
  have a2 : ∑ v, ∑ i, triangleVector G M v * triangleVector G (L i) v = 63 * (-2 * (p : ℤ)) := by
    rw [Finset.sum_comm]
    simp only [sum_triangleVector_mul hG, hM, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have a3 : ∑ v, ∑ i, ∑ j, triangleVector G (L i) v * triangleVector G (L j) v =
      63 * ((p : ℤ) ^ 2 + 3 * p -
        ∑ i, ∑ j, (if i = j then (0 : ℤ) else (crossEdges G (L i).1 (L j).1 : ℤ))) := by
    rw [Finset.sum_comm]
    have inner : ∀ i, ∑ v, ∑ j, triangleVector G (L i) v * triangleVector G (L j) v =
        ∑ j, 63 * triangleGram G (L i) (L j) := by
      intro i
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => sum_triangleVector_mul hG (L i) (L j)
    rw [Finset.sum_congr rfl fun i _ => inner i]
    simp only [hS, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  have total : ∑ v, ((p : ℤ) * triangleVector G M v + 2 * ∑ i, triangleVector G (L i) v) ^ 2 =
      63 * (12 * (p : ℤ) -
        4 * ∑ i, ∑ j, (if i = j then (0 : ℤ) else (crossEdges G (L i).1 (L j).1 : ℤ))) := by
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, a1, a2, a3]
    ring
  have nonneg : (0 : ℤ) ≤ ∑ v, ((p : ℤ) * triangleVector G M v +
      2 * ∑ i, triangleVector G (L i) v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  rw [total] at nonneg
  have cast : ((∑ i, ∑ j, (if i = j then 0 else crossEdges G (L i).1 (L j).1) : ℕ) : ℤ) =
      ∑ i, ∑ j, (if i = j then (0 : ℤ) else (crossEdges G (L i).1 (L j).1 : ℤ)) := by
    push_cast
    rfl
  have : ((∑ i, ∑ j, (if i = j then 0 else crossEdges G (L i).1 (L j).1) : ℕ) : ℤ) ≤ 3 * (p : ℤ) := by
    rw [cast]
    linarith
  exact_mod_cast this

end Conway99
