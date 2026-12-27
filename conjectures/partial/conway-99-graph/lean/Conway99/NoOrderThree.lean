module

public import Conway99.DiscriminantClash
public import Conway99.IntegerAdjacency
public import Conway99.ThreeAction
public import Conway99.FreeChart
public import Conway99.PlaneFixed

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

section ShiftMatrix

variable {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

def cubeRoot : ZMod 3 → Eis := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩]

theorem cubeRoot_add : ∀ i j : ZMod 3, cubeRoot (i + j) = cubeRoot i * cubeRoot j := by decide

theorem cubeRoot_star : ∀ i : ZMod 3, star (cubeRoot i) = cubeRoot (-i) := by decide

theorem cubeRoot_zero : cubeRoot 0 = 1 := by decide

theorem sum_cubeRoot : ∑ i : ZMod 3, cubeRoot i = 0 := by decide

theorem toThree_cubeRoot : ∀ i : ZMod 3, Eis.toThree (cubeRoot i) = 1 := by
  intro i
  fin_cases i
  · simp [cubeRoot, Eis.toThree, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · simp [cubeRoot, Eis.toThree]
  · simp only [cubeRoot, Eis.toThree]
    rfl

theorem shift_clash [Nonempty α] (A : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) ℤ)
    (hcard : 3 * Fintype.card α + Fintype.card γ = 99) (hsymm : Aᵀ = A)
    (hAA : A * A = (12 : ℤ) • 1 + (2 : ℤ) • Matrix.of (fun _ _ => 1) - A)
    (hAO : A * Matrix.of (fun _ _ => 1) =
      (14 : ℤ) • (Matrix.of fun _ _ => 1 : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) ℤ))
    (hshift : ∀ a b i j c, A (Sum.inl (a, i + c)) (Sum.inl (b, j + c)) =
      A (Sum.inl (a, i)) (Sum.inl (b, j)))
    (hfix : ∀ a i c g, A (Sum.inl (a, i + c)) (Sum.inr g) = A (Sum.inl (a, i)) (Sum.inr g))
    (hclique : ∀ f g, A (Sum.inr f) (Sum.inr g) = if f = g then 0 else 1) : False := by
  set O : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) ℤ := Matrix.of fun _ _ => 1 with hO
  have hA : ∀ x y, A x y = A y x := fun x y => congrFun (congrFun hsymm y) x
  have hfix0 : ∀ a i g, A (Sum.inl (a, i)) (Sum.inr g) = A (Sum.inl (a, 0)) (Sum.inr g) := by
    intro a i g
    have h := hfix a 0 i g
    rwa [zero_add] at h
  have hfix1 : ∀ a i g, A (Sum.inr g) (Sum.inl (a, i)) = A (Sum.inr g) (Sum.inl (a, 0)) := by
    intro a i g
    rw [hA, hfix0, hA]
  have hsh0 : ∀ a b i j, A (Sum.inl (a, i)) (Sum.inl (b, i + j)) =
      A (Sum.inl (a, 0)) (Sum.inl (b, j)) := by
    intro a b i j
    have h := hshift a b 0 j i
    rwa [zero_add, add_comm j i] at h
  let Q : Matrix (α ⊕ γ) (α ⊕ γ) ℤ := Matrix.of fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => ∑ j, A (Sum.inl (a, 0)) (Sum.inl (b, j))
    | Sum.inl a, Sum.inr g => 3 * A (Sum.inl (a, 0)) (Sum.inr g)
    | Sum.inr f, Sum.inl b => A (Sum.inr f) (Sum.inl (b, 0))
    | Sum.inr f, Sum.inr g => A (Sum.inr f) (Sum.inr g)
  let H : Matrix ((α × ZMod 3) ⊕ γ) (α ⊕ γ) ℤ := Matrix.of fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => if a.1 = b then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr f, Sum.inr g => if f = g then 3 else 0
  have hHl : ∀ {κ : Type _} (X : Matrix (α ⊕ γ) κ ℤ) a i k,
      (H * X) (Sum.inl (a, i)) k = X (Sum.inl a) k := by
    intro κ X a i k
    simp [Matrix.mul_apply, Fintype.sum_sum_type, H]
  have hHr : ∀ {κ : Type _} (X : Matrix (α ⊕ γ) κ ℤ) f k,
      (H * X) (Sum.inr f) k = 3 * X (Sum.inr f) k := by
    intro κ X f k
    simp [Matrix.mul_apply, Fintype.sum_sum_type, H]
  have hHcancel : ∀ X Y : Matrix (α ⊕ γ) (α ⊕ γ) ℤ, H * X = H * Y → X = Y := by
    intro X Y h
    ext x k
    rcases x with a | f
    · have h1 := congrFun (congrFun h (Sum.inl (a, 0))) k
      rwa [hHl, hHl] at h1
    · have h1 := congrFun (congrFun h (Sum.inr f)) k
      rw [hHr, hHr] at h1
      omega
  have hRl : ∀ (X : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) ℤ) x b,
      (X * H) x (Sum.inl b) = ∑ j, X x (Sum.inl (b, j)) := by
    intro X x b
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, H, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_comm]
    simp
  have hRr : ∀ (X : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) ℤ) x g,
      (X * H) x (Sum.inr g) = 3 * X x (Sum.inr g) := by
    intro X x g
    simp [Matrix.mul_apply, Fintype.sum_sum_type, H, mul_comm]
  have hAH : A * H = H * Q := by
    ext x y
    rcases x with ⟨a, i⟩ | f <;> rcases y with b | g
    · rw [hRl, hHl]
      change _ = ∑ j, A (Sum.inl (a, 0)) (Sum.inl (b, j))
      rw [← Equiv.sum_comp (Equiv.addLeft i)]
      exact Finset.sum_congr rfl fun j _ => hsh0 a b i j
    · rw [hRr, hHl, hfix0]
      rfl
    · rw [hRl, hHr]
      change _ = 3 * A (Sum.inr f) (Sum.inl (b, 0))
      rw [Finset.sum_congr rfl fun j _ => hfix1 b j f, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      rfl
    · rw [hRr, hHr]
      rfl
  have hOH : O * H = H * orbitOnes α γ := by
    ext x y
    rcases x with ⟨a, i⟩ | f <;> rcases y with b | g
    · rw [hRl, hHl]
      simp [hO, orbitOnes, orbitSizes]
    · rw [hRr, hHl]
      simp [hO, orbitOnes, orbitSizes]
    · rw [hRl, hHr]
      simp [hO, orbitOnes, orbitSizes]
    · rw [hRr, hHr]
      simp [hO, orbitOnes, orbitSizes]
  have hQQ : Q * Q = (12 : ℤ) • 1 + (2 : ℤ) • orbitOnes α γ - Q := by
    apply hHcancel
    rw [← Matrix.mul_assoc, ← hAH, Matrix.mul_assoc, ← hAH, ← Matrix.mul_assoc, hAA]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hOH, hAH]
  have hQJ : Q * orbitOnes α γ = (14 : ℤ) • orbitOnes α γ := by
    apply hHcancel
    rw [← Matrix.mul_assoc, ← hAH, Matrix.mul_assoc, ← hOH, ← Matrix.mul_assoc, hAO,
      Matrix.smul_mul, hOH, Matrix.mul_smul]
  have hHH : Hᵀ * H = (3 : ℤ) • orbitWeight α γ := by
    ext x y
    rcases x with a | f <;> rcases y with b | g
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, H,
        Matrix.transpose_apply, Matrix.of_apply, orbitWeight, Matrix.smul_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, Ne.symm hab]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, H, orbitWeight]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, H, orbitWeight]
    · by_cases hfg : f = g
      · subst hfg
        simp [Matrix.mul_apply, Fintype.sum_sum_type, H, orbitWeight]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, H, orbitWeight, hfg, Ne.symm hfg]
  have hQD : Qᵀ * orbitWeight α γ = orbitWeight α γ * Q := by
    have h1 : (3 : ℤ) • (Qᵀ * orbitWeight α γ) = (3 : ℤ) • (orbitWeight α γ * Q) := by
      rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hHH, ← Matrix.mul_assoc,
        ← Matrix.transpose_mul, ← hAH, Matrix.transpose_mul, hsymm, Matrix.mul_assoc, hAH,
        ← Matrix.mul_assoc]
    exact smul_right_injective _ (by norm_num) h1
  let Ac : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) Eis := A.map (Int.castRingHom Eis)
  let F : Matrix ((α × ZMod 3) ⊕ γ) α Eis := Matrix.of fun x b =>
    match x with
    | Sum.inl a => if a.1 = b then cubeRoot a.2 else 0
    | Sum.inr _ => 0
  let M : Matrix α α Eis := Matrix.of fun a b =>
    ∑ j, (A (Sum.inl (a, 0)) (Sum.inl (b, j)) : Eis) * cubeRoot j
  have hFl : ∀ (X : Matrix α α Eis) a i b,
      (F * X) (Sum.inl (a, i)) b = cubeRoot i * X a b := by
    intro X a i b
    simp [Matrix.mul_apply, F]
  have hFr : ∀ (X : Matrix α α Eis) f b, (F * X) (Sum.inr f) b = 0 := by
    intro X f b
    simp [Matrix.mul_apply, F]
  have hFcancel : ∀ X Y : Matrix α α Eis, F * X = F * Y → X = Y := by
    intro X Y h
    ext1 a b
    have h1 := congrFun (congrFun h (Sum.inl (a, 0))) b
    rwa [hFl, hFl, cubeRoot_zero, one_mul, one_mul] at h1
  have hGF : ∀ (X : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) Eis) x b,
      (X * F) x b = ∑ j, X x (Sum.inl (b, j)) * cubeRoot j := by
    intro X x b
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, F, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_comm]
    simp
  have hAF : Ac * F = F * M := by
    ext1 x b
    rcases x with ⟨a, i⟩ | f
    · rw [hGF, hFl]
      change _ = cubeRoot i * ∑ j, (A (Sum.inl (a, 0)) (Sum.inl (b, j)) : Eis) * cubeRoot j
      rw [← Equiv.sum_comp (Equiv.addLeft i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((A (Sum.inl (a, i)) (Sum.inl (b, i + j)) : ℤ) : Eis) * cubeRoot (i + j) = _
      rw [hsh0, cubeRoot_add]
      ring
    · rw [hGF, hFr]
      have h1 : ∀ j, Ac (Sum.inr f) (Sum.inl (b, j)) * cubeRoot j =
          Ac (Sum.inr f) (Sum.inl (b, 0)) * cubeRoot j := by
        intro j
        change ((A (Sum.inr f) (Sum.inl (b, j)) : ℤ) : Eis) * _ =
          ((A (Sum.inr f) (Sum.inl (b, 0)) : ℤ) : Eis) * _
        rw [hfix1]
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, sum_cubeRoot, mul_zero]
  have hOF : (Matrix.of fun _ _ => 1 : Matrix ((α × ZMod 3) ⊕ γ) ((α × ZMod 3) ⊕ γ) Eis) * F
      = 0 := by
    ext1 x b
    rw [hGF]
    simp only [Matrix.of_apply, one_mul, sum_cubeRoot, Matrix.zero_apply]
  have hAcAc : Ac * Ac = (12 : Eis) • 1 + (2 : Eis) • Matrix.of (fun _ _ => 1) - Ac := by
    change A.map _ * A.map _ = _
    rw [← Matrix.map_mul, hAA]
    ext1 x y
    simp only [hO, Ac, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, map_sub, map_add, map_mul, map_ofNat]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq, map_one]
    · simp only [Matrix.one_apply_ne hxy, map_zero]
  have hMM : M * M = (12 : Eis) • 1 - M := by
    apply hFcancel
    rw [← Matrix.mul_assoc, ← hAF, Matrix.mul_assoc, ← hAF, ← Matrix.mul_assoc, hAcAc]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, hOF, hAF, smul_zero, add_zero]
  have hMH : Mᴴ = M := by
    ext1 a b
    rw [Matrix.conjTranspose_apply]
    change star (∑ j, (A (Sum.inl (b, 0)) (Sum.inl (a, j)) : Eis) * cubeRoot j) =
      ∑ j, (A (Sum.inl (a, 0)) (Sum.inl (b, j)) : Eis) * cubeRoot j
    rw [star_sum, ← Equiv.sum_comp (Equiv.neg (ZMod 3))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star ((A (Sum.inl (b, 0)) (Sum.inl (a, -j)) : Eis) * cubeRoot (-j)) = _
    rw [star_mul, cubeRoot_star, neg_neg, star_intCast, mul_comm, hA, ← hsh0 a b (-j) j,
      neg_add_cancel]
  refine orbit_clash Q M hcard hQD hQQ hQJ hMH hMM ?_ hclique
  intro a b
  change Eis.toThree (∑ j, (A (Sum.inl (a, 0)) (Sum.inl (b, j)) : Eis) * cubeRoot j) =
    ((∑ j, A (Sum.inl (a, 0)) (Sum.inl (b, j)) : ℤ) : ZMod 3)
  rw [map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, toThree_cubeRoot, mul_one, map_intCast]

end ShiftMatrix

section NoOrderThree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem orderOf_ne_three (hG : IsConway99 G) (g : SimpleGraph.Aut G) : orderOf g ≠ 3 := by
  classical
  intro hord
  have h3 : g ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have hfixcard : (fixedFinset g).card ≤ 3 := by
    have hmem := fixed_card_of_order_three hG g hord
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  obtain ⟨n, C, hact, hrest⟩ := exists_freeChart (threeAct g) (threeAct_add g h3)
  have hrest' : ∀ v, v ∈ C.rest ↔ g v = v := by
    intro v
    rw [hrest]
    constructor
    · rintro ⟨c, hc, hcv⟩
      rcases zmod_three_cases c with rfl | rfl | rfl
      · exact absurd rfl hc
      · rwa [threeAct_one] at hcv
      · rw [threeAct_two, pow_two, SimpleGraph.Aut.mul_apply] at hcv
        have h := apply_apply_apply g h3 v
        rwa [hcv] at h
    · intro h
      exact ⟨1, by decide, by rwa [threeAct_one]⟩
  have hcardrest : C.rest.card ≤ 3 := by
    have : C.rest = fixedFinset g := by
      ext v
      rw [hrest', fixedFinset, Finset.mem_filter]
      simp
    rwa [this]
  let γ := {v : V // v ∈ C.rest}
  let f : (Fin n × ZMod 3) ⊕ γ → V := Sum.elim C.Ψ Subtype.val
  have hf : Function.Bijective f := by
    constructor
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (C.inj h)
      · exact absurd h ((C.mem_rest y.1).mp y.2 x)
      · exact absurd h.symm ((C.mem_rest x.1).mp x.2 y)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro v
      by_cases hv : v ∈ C.rest
      · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
      · rw [C.mem_rest] at hv
        push Not at hv
        obtain ⟨x, hx⟩ := hv
        exact ⟨Sum.inl x, hx⟩
  let e : (Fin n × ZMod 3) ⊕ γ ≃ V := Equiv.ofBijective f hf
  have hcardV := C.card_eq
  rw [hG.card_eq, ZMod.card] at hcardV
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcardγ : Fintype.card γ = C.rest.card := Fintype.card_coe _
  let A : Matrix ((Fin n × ZMod 3) ⊕ γ) ((Fin n × ZMod 3) ⊕ γ) ℤ :=
    (G.adjMatrix ℤ).submatrix e e
  have hA : ∀ x y, A x y = if G.Adj (f x) (f y) then 1 else 0 := fun _ _ => rfl
  refine shift_clash A ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.card_fin, hcardγ]
    omega
  · ext x y
    rw [Matrix.transpose_apply, hA, hA]
    simp only [G.adj_comm (f y) (f x)]
  · ext x y
    have h := adjMatrix_int_sq hG (e x) (e y)
    rw [← Equiv.sum_comp e] at h
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix.one_apply]
    simp only [e.injective.eq_iff] at h
    exact h
  · ext x y
    have h := hG.degree_eq (e x)
    unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
    rw [Finset.card_filter, ← Equiv.sum_comp e] at h
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    have h1 := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h1
    exact h1
  · intro a b i j c
    rw [hA, hA]
    exact if_congr (C.adj_shift c a b i j) rfl rfl
  · intro a i c w
    rw [hA, hA]
    refine if_congr ?_ rfl rfl
    change G.Adj (C.Ψ (a, i + c)) w.1 ↔ G.Adj (C.Ψ (a, i)) w.1
    have hw : C.act c w.1 = w.1 := by
      have hg := (hrest' w.1).mp w.2
      rw [hact]
      rcases zmod_three_cases c with rfl | rfl | rfl
      · rw [← hact, C.act_zero]
        rfl
      · rwa [threeAct_one]
      · rw [threeAct_two, pow_two, SimpleGraph.Aut.mul_apply, hg, hg]
    rw [← C.shift a i c]
    conv_lhs => rw [← hw]
    exact (C.act c).map_rel_iff
  · intro x y
    rw [hA]
    by_cases hxy : x = y
    · subst hxy
      simp [G.not_adj_self]
    · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      have hadj : G.Adj (f (Sum.inr x)) (f (Sum.inr y)) :=
        adj_of_fixed_of_pow_three hG g h3 hfixcard ((hrest' x.1).mp x.2)
          ((hrest' y.1).mp y.2) hne
      simp [hadj, hxy]

theorem not_three_dvd_card_aut (hG : IsConway99 G) : ¬ 3 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 h
  exact orderOf_ne_three hG g hg

end NoOrderThree

end Conway99
