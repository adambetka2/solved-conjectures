module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Equiv

def binaryJ : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

lemma binaryJ_sq : binaryJ * binaryJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma binaryJ_transpose : binaryJᵀ = binaryJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma binaryJ_det : binaryJ.det = 1 := by
  decide

lemma zmod2_perm_sign {m : Type*} [Fintype m] [DecidableEq m] (σ : Perm m) :
    ((Perm.sign σ : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sum_involution_zmod2 {β : Type*} [DecidableEq β] (S : Finset β) (f : β → ZMod 2)
    (g : β → β) (hg_mem : ∀ x ∈ S, g x ∈ S) (hg_inv : ∀ x ∈ S, g (g x) = x)
    (hf : ∀ x ∈ S, f (g x) = f x) :
    ∑ x ∈ S, f x = ∑ x ∈ S.filter (fun x => g x = x), f x := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => g x = x)]
  have hzero : ∑ x ∈ S.filter (fun x => g x ≠ x), f x = 0 := by
    refine Finset.sum_involution (fun x _ => g x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hf x (Finset.mem_filter.mp hx).1, zmod2_add_self]
    · intro x hx _
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hne := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hg_mem x hxS, ?_⟩
      intro heq
      rw [hg_inv x hxS] at heq
      exact hne heq.symm
    · intro x hx
      exact hg_inv x (Finset.mem_filter.mp hx).1
  rw [hzero, add_zero]

lemma det_mul_aux_rect {m K R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {M : Matrix m K R} {N : Matrix K m R} {f : m → K} (hf : ¬ Function.Injective f) :
    (∑ σ : Perm m, (Perm.sign σ : R) * ∏ i, M (σ i) (f i) * N (f i) i) = 0 := by
  obtain ⟨i, j, hfij, hij⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    unfold Function.Injective at hf
    push Not at hf
    exact hf
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap i j) ?_ ?_ ?_ ?_
  · intro σ _
    have hprod : (∏ x, M (σ x) (f x)) = ∏ x, M ((σ * Equiv.swap i j) x) (f x) :=
      Fintype.prod_equiv (Equiv.swap i j) _ _ (by simp [Equiv.apply_swap_eq_self hfij])
    simp [hprod, Perm.sign_swap hij, -Perm.sign_swap', Finset.prod_mul_distrib]
  · intro σ _ _
    exact (not_congr mul_swap_eq_iff).mpr hij
  · intro _ _
    exact Finset.mem_univ _
  · intro σ _
    exact mul_swap_involutive i j σ

noncomputable def submatrixEquiv {m K : Type*} [Fintype m] [DecidableEq K]
    (s : Finset K) (hs : s.card = Fintype.card m) : m ≃ ↥s :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, hs])

noncomputable def rectMinorProd {m K R : Type*} [Fintype m] [DecidableEq m] [DecidableEq K]
    [CommRing R] (M : Matrix m K R) (N : Matrix K m R) (s : Finset K) : R :=
  if hs : s.card = Fintype.card m then
    let e := submatrixEquiv (m := m) s hs
    (M.submatrix id (fun i => (e i : K))).det * (N.submatrix (fun i => (e i : K)) id).det
  else 0

lemma rectMinorProd_eq {m K R : Type*} [Fintype m] [DecidableEq m] [DecidableEq K]
    [CommRing R] (M : Matrix m K R) (N : Matrix K m R) (s : Finset K) (e' : m ≃ ↥s) :
    rectMinorProd M N s =
      (M.submatrix id (fun i => (e' i : K))).det * (N.submatrix (fun i => (e' i : K)) id).det := by
  have hs : s.card = Fintype.card m := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e').symm
  simp only [rectMinorProd, hs, ↓reduceDIte]
  let e := submatrixEquiv (m := m) s hs
  let τ : Perm m := e'.trans e.symm
  have hcomp : (fun i => (e' i : K)) = (fun i => (e (τ i) : K)) := by
    funext i
    simp [τ]
  have hM : M.submatrix id (fun i => (e' i : K)) =
      (M.submatrix id (fun i => (e i : K))).submatrix id τ := by
    ext i j
    simp [hcomp]
  have hN : N.submatrix (fun i => (e' i : K)) id =
      (N.submatrix (fun i => (e i : K)) id).submatrix τ id := by
    ext i j
    simp [hcomp]
  rw [hM, hN, Matrix.det_permute', Matrix.det_permute]
  have hsq : ((Perm.sign τ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) = 1 := by
    rw [← Int.cast_mul]
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
  calc (M.submatrix id (fun i => (e i : K))).det * (N.submatrix (fun i => (e i : K)) id).det
      = (((Perm.sign τ : ℤ) : R) * ((Perm.sign τ : ℤ) : R)) *
          ((M.submatrix id (fun i => (e i : K))).det *
            (N.submatrix (fun i => (e i : K)) id).det) := by rw [hsq, one_mul]
    _ = ((Perm.sign τ : ℤ) : R) * (M.submatrix id (fun i => (e i : K))).det *
          (((Perm.sign τ : ℤ) : R) * (N.submatrix (fun i => (e i : K)) id).det) := by ring

theorem det_mul_rectangular {m K R : Type*} [Fintype m] [DecidableEq m]
    [Fintype K] [DecidableEq K] [CommRing R] (M : Matrix m K R) (N : Matrix K m R) :
    (M * N).det =
      ∑ s ∈ (Finset.univ : Finset K).powersetCard (Fintype.card m), rectMinorProd M N s := by
  let F : (m → K) → R := fun f =>
    ∑ σ : Perm m, (Perm.sign σ : R) * ∏ i, M (σ i) (f i) * N (f i) i
  have h1 : (M * N).det = ∑ f : m → K, F f := by
    simp only [F, Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
      Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  have h2 : ∑ f : m → K, F f = ∑ f ∈ Finset.univ.filter Function.Injective, F f := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnf => ?_).symm
    exact det_mul_aux_rect (by simpa using hnf)
  have hmaps : ∀ f ∈ (Finset.univ : Finset (m → K)).filter Function.Injective,
      (Finset.univ : Finset m).image f ∈ (Finset.univ : Finset K).powersetCard (Fintype.card m) := by
    intro f hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ]
  rw [h1, h2, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcard : s.card = Fintype.card m := (Finset.mem_powersetCard.mp hs).2
  let e := submatrixEquiv (m := m) s hcard
  have hbij : ∑ f ∈ ((Finset.univ : Finset (m → K)).filter Function.Injective).filter
        (fun f => (Finset.univ : Finset m).image f = s), F f =
      ∑ τ : Perm m, F (fun i => (e (τ i) : K)) := by
    symm
    refine Finset.sum_bij (fun (τ : Perm m) _ => fun i => (e (τ i) : K)) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, Subtype.val_injective.comp (e.injective.comp τ.injective)⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e (τ i)).2
      · intro hx
        exact ⟨τ.symm (e.symm ⟨x, hx⟩), by simp⟩
    · intro τ₁ _ τ₂ _ h
      ext i
      exact e.injective (Subtype.ext (congrFun h i))
    · intro f hf
      rw [Finset.mem_filter, Finset.mem_filter] at hf
      rcases hf with ⟨⟨_, hinj⟩, him⟩
      have hmem : ∀ i : m, f i ∈ s := fun i => him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      let g : m → m := fun i => e.symm ⟨f i, hmem i⟩
      have hginj : Function.Injective g := by
        intro i j hij
        have h1 : (⟨f i, hmem i⟩ : ↥s) = ⟨f j, hmem j⟩ := e.symm.injective hij
        exact hinj (congrArg Subtype.val h1)
      let τ : Perm m := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      funext i
      change (e (g i) : K) = f i
      simp [g]
    · intro _ _
      rfl
  rw [hbij]
  simp only [rectMinorProd, hcard, ↓reduceDIte]
  have hterm : ∀ τ : Perm m, F (fun i => (e (τ i) : K)) =
      (M.submatrix id (fun i => (e i : K))).det *
        ((Perm.sign τ : R) * ∏ i, N (e (τ i)) i) := by
    intro τ
    have hF : F (fun i => (e (τ i) : K)) =
        (∏ i, N (e (τ i)) i) *
          ((M.submatrix id (fun i => (e i : K))).submatrix id τ).det := by
      simp only [F, Finset.prod_mul_distrib, Matrix.det_apply', Finset.mul_sum,
        Matrix.submatrix_apply, id_eq]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hF, Matrix.det_permute']
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  simp [Matrix.det_apply', e]

noncomputable def binaryColMinor {m K : Type*} [Fintype m] [DecidableEq m] [DecidableEq K]
    (M : Matrix m K (ZMod 2)) (s : Finset K) : ZMod 2 :=
  if hs : s.card = Fintype.card m then
    let e := submatrixEquiv (m := m) s hs
    (M.submatrix id (fun i => (e i : K))).det
  else 0

lemma binaryColMinor_eq {m K : Type*} [Fintype m] [DecidableEq m] [DecidableEq K]
    (M : Matrix m K (ZMod 2)) (s : Finset K) (e' : m ≃ ↥s) :
    binaryColMinor M s = (M.submatrix id (fun i => (e' i : K))).det := by
  have hs : s.card = Fintype.card m := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e').symm
  simp only [binaryColMinor, hs, ↓reduceDIte]
  let e := submatrixEquiv (m := m) s hs
  let τ : Perm m := e'.trans e.symm
  have hM : M.submatrix id (fun i => (e' i : K)) =
      (M.submatrix id (fun i => (e i : K))).submatrix id τ := by
    ext i j
    simp [τ]
  rw [hM, Matrix.det_permute']
  have hsign : ((Perm.sign τ : ℤ) : ZMod 2) = 1 := zmod2_perm_sign τ
  change (M.submatrix id (fun i => (e i : K))).det =
    ((Perm.sign τ : ℤ) : ZMod 2) * (M.submatrix id (fun i => (e i : K))).det
  rw [hsign, one_mul]

def blockMatrix {m α : Type*} (C : α → Matrix m (Fin 2) (ZMod 2)) :
    Matrix m (α × Fin 2) (ZMod 2) :=
  Matrix.of fun i p => C p.1 i p.2

theorem det_sum_binary_blocks {m α : Type*} [Fintype m] [DecidableEq m] [DecidableEq α]
    {k : ℕ} (hm : Fintype.card m = 2 * k) (S : Finset α)
    (C : α → Matrix m (Fin 2) (ZMod 2)) :
    (∑ L ∈ S, C L * binaryJ * (C L)ᵀ).det =
      ∑ U ∈ S.powersetCard k,
        binaryColMinor (blockMatrix C) (U ×ˢ (Finset.univ : Finset (Fin 2))) := by
  let X : Matrix m (↥S × Fin 2) (ZMod 2) := Matrix.of fun i p => C p.1.1 i p.2
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let σ : (↥S × Fin 2) ≃ (↥S × Fin 2) := Equiv.prodCongr (Equiv.refl ↥S) sw
  let Y : Matrix (↥S × Fin 2) m (ZMod 2) := (X.submatrix id σ)ᵀ
  have hsw_inv : ∀ a : Fin 2, sw (sw a) = a := fun a => by fin_cases a <;> rfl
  have hσ_inv : ∀ p, σ (σ p) = p := fun ⟨L, a⟩ => Prod.ext rfl (hsw_inv a)
  have hXY : X * Y = ∑ L ∈ S, C L * binaryJ * (C L)ᵀ := by
    ext i j
    simp only [X, Y, σ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, Matrix.sum_apply, Fintype.sum_prod_type, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply]
    rw [Finset.sum_coe_sort S (fun L => ∑ b : Fin 2, C L i b * C L j (sw b))]
    refine Finset.sum_congr rfl fun L _ => ?_
    simp [binaryJ, Fin.sum_univ_two, sw]
    ring
  rw [← hXY, det_mul_rectangular]
  have hprod : ∀ I ∈ (Finset.univ : Finset (↥S × Fin 2)).powersetCard (Fintype.card m),
      rectMinorProd X Y I =
        binaryColMinor X I * binaryColMinor X (I.map σ.toEmbedding) := by
    intro I hI
    have hcard : I.card = Fintype.card m := (Finset.mem_powersetCard.mp hI).2
    let e := submatrixEquiv (m := m) I hcard
    rw [rectMinorProd_eq X Y I e, binaryColMinor_eq X I e]
    congr 1
    let e' : m ≃ ↥(I.map σ.toEmbedding) :=
      { toFun := fun i => ⟨σ (e i), Finset.mem_map_of_mem σ.toEmbedding (e i).2⟩
        invFun := fun p => e.symm ⟨σ p.1, by
          obtain ⟨q, hqI, hqp⟩ := Finset.mem_map.mp p.2
          have : σ p.1 = q := by rw [← hqp]; exact hσ_inv q
          rwa [this]⟩
        left_inv := fun i => by
          apply e.injective
          apply Subtype.ext
          change (e (e.symm ⟨σ (σ (e i).1), _⟩)).1 = (e i).1
          simp [hσ_inv]
        right_inv := fun p => by
          apply Subtype.ext
          change σ (e (e.symm ⟨σ p.1, _⟩)).1 = p.1
          simp [hσ_inv] }
    rw [binaryColMinor_eq X (I.map σ.toEmbedding) e', ← Matrix.det_transpose]
    congr 1
  rw [Finset.sum_congr rfl hprod]
  let P := (Finset.univ : Finset (↥S × Fin 2)).powersetCard (Fintype.card m)
  let g : Finset (↥S × Fin 2) → Finset (↥S × Fin 2) := fun I => I.map σ.toEmbedding
  have hg_mem : ∀ I ∈ P, g I ∈ P := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hI.2]⟩
  have hg_inv : ∀ I ∈ P, g (g I) = I := by
    intro I _
    ext p
    simp only [g, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      rwa [hσ_inv]
    · intro hp
      exact ⟨σ p, ⟨p, hp, rfl⟩, hσ_inv p⟩
  have hf_inv : ∀ I ∈ P,
      binaryColMinor X (g I) * binaryColMinor X (g (g I)) =
        binaryColMinor X I * binaryColMinor X (g I) := by
    intro I hI
    rw [hg_inv I hI, mul_comm]
  rw [sum_involution_zmod2 P (fun I => binaryColMinor X I * binaryColMinor X (g I))
    g hg_mem hg_inv hf_inv]
  have hdiag : ∀ I ∈ P.filter (fun I => g I = I),
      binaryColMinor X I * binaryColMinor X (g I) = binaryColMinor X I := by
    intro I hI
    rw [(Finset.mem_filter.mp hI).2, zmod2_mul_self]
  rw [Finset.sum_congr rfl hdiag]
  symm
  refine Finset.sum_bij
    (fun (U : Finset α) (hU : U ∈ S.powersetCard k) =>
      ((S.attach.filter fun L => L.1 ∈ U) ×ˢ (Finset.univ : Finset (Fin 2))))
    ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hUS, hUk⟩ := Finset.mem_powersetCard.mp hU
    have hcardU : (S.attach.filter fun L => L.1 ∈ U).card = k := by
      rw [← hUk]
      refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
      · intro L hL
        exact (Finset.mem_filter.mp hL).2
      · intro L₁ _ L₂ _ h
        exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, hUS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_product, hcardU, Finset.card_univ, Fintype.card_fin, hm, mul_comm]
    · ext ⟨L, a⟩
      simp only [g, Finset.mem_map, Finset.mem_product, Finset.mem_filter, Finset.mem_attach,
        true_and, Finset.mem_univ, and_true, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨L', a'⟩, hL', hEq⟩
        have : L' = L := congrArg Prod.fst hEq
        rwa [← this]
      · intro hLU
        exact ⟨⟨L, sw a⟩, hLU, Prod.ext rfl (hsw_inv a)⟩
  · intro U₁ hU₁ U₂ hU₂ hEq
    have hU₁S := (Finset.mem_powersetCard.mp hU₁).1
    have hU₂S := (Finset.mem_powersetCard.mp hU₂).1
    ext x
    constructor
    · intro hx
      have hmem : ((⟨x, hU₁S hx⟩ : ↥S), (0 : Fin 2)) ∈
          (S.attach.filter fun L => L.1 ∈ U₁) ×ˢ (Finset.univ : Finset (Fin 2)) := by
        simp [hx]
      rw [hEq] at hmem
      simpa using hmem
    · intro hx
      have hmem : ((⟨x, hU₂S hx⟩ : ↥S), (0 : Fin 2)) ∈
          (S.attach.filter fun L => L.1 ∈ U₂) ×ˢ (Finset.univ : Finset (Fin 2)) := by
        simp [hx]
      rw [← hEq] at hmem
      simpa using hmem
  · intro I hI
    obtain ⟨hIP, hIfix⟩ := Finset.mem_filter.mp hI
    have hIcard : I.card = Fintype.card m := (Finset.mem_powersetCard.mp hIP).2
    let U : Finset α := I.image fun p => p.1.1
    have hUS : U ⊆ S := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact p.1.2
    have hIeq : (S.attach.filter fun L => L.1 ∈ U) ×ˢ (Finset.univ : Finset (Fin 2)) = I := by
      ext ⟨L, a⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_univ, and_true, U, Finset.mem_image]
      constructor
      · rintro ⟨⟨L', b⟩, hmem, hLL'⟩
        have hL : L' = L := Subtype.ext hLL'
        subst hL
        by_cases hab : a = b
        · rwa [hab]
        · have hsw : sw b = a := by
            fin_cases a <;> fin_cases b <;> simp_all [sw]
          have hmap : σ (L', b) ∈ g I := Finset.mem_map_of_mem σ.toEmbedding hmem
          rw [hIfix] at hmap
          simpa [σ, hsw] using hmap
      · intro hmem
        exact ⟨⟨L, a⟩, hmem, rfl⟩
    have hcardU : (S.attach.filter fun L => L.1 ∈ U).card = U.card := by
      refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
      · intro L hL
        exact (Finset.mem_filter.mp hL).2
      · intro L₁ _ L₂ _ h
        exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, hUS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩
    have hUk : U.card = k := by
      have hc := congrArg Finset.card hIeq
      rw [Finset.card_product, hcardU, Finset.card_univ, Fintype.card_fin, hIcard, hm] at hc
      omega
    exact ⟨U, Finset.mem_powersetCard.mpr ⟨hUS, hUk⟩, hIeq⟩
  · intro U hU
    obtain ⟨hUS, hUk⟩ := Finset.mem_powersetCard.mp hU
    have hcard1 : (U ×ˢ (Finset.univ : Finset (Fin 2))).card = Fintype.card m := by
      rw [Finset.card_product, hUk, Finset.card_univ, Fintype.card_fin, hm, mul_comm]
    let e1 := submatrixEquiv (m := m) (U ×ˢ (Finset.univ : Finset (Fin 2))) hcard1
    let e2 : m ≃ ↥((S.attach.filter fun L => L.1 ∈ U) ×ˢ (Finset.univ : Finset (Fin 2))) :=
      { toFun := fun i =>
          let p := e1 i
          have hpU : p.1.1 ∈ U := (Finset.mem_product.mp p.2).1
          ⟨(⟨p.1.1, hUS hpU⟩, p.1.2), by simp [hpU]⟩
        invFun := fun q =>
          have hqU : q.1.1.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_product.mp q.2).1).2
          e1.symm ⟨(q.1.1.1, q.1.2), Finset.mem_product.mpr ⟨hqU, Finset.mem_univ _⟩⟩
        left_inv := fun i => by
          apply e1.injective
          apply Subtype.ext
          simp
        right_inv := fun q => by
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext
            simp
          · simp }
    rw [binaryColMinor_eq (blockMatrix C) _ e1, binaryColMinor_eq X _ e2]
    rfl

lemma det_fromBlocks_offDiag_zmod2 {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n (ZMod 2)) :
    (Matrix.fromBlocks (0 : Matrix n n (ZMod 2)) P Q 0).det = P.det * Q.det := by
  let M := Matrix.fromBlocks (0 : Matrix n n (ZMod 2)) P Q 0
  have hswap : M.submatrix (Equiv.sumComm n n) id = Matrix.fromBlocks Q 0 0 P := by
    ext (i | i) (j | j) <;> rfl
  have hperm := Matrix.det_permute (Equiv.sumComm n n) M
  rw [hswap, Matrix.det_fromBlocks_zero₁₂, mul_comm Q.det P.det] at hperm
  have hsign : ((Perm.sign (Equiv.sumComm n n) : ℤ) : ZMod 2) = 1 :=
    zmod2_perm_sign (Equiv.sumComm n n)
  change P.det * Q.det = ((Perm.sign (Equiv.sumComm n n) : ℤ) : ZMod 2) * M.det at hperm
  rw [hsign, one_mul] at hperm
  exact hperm.symm

end Conway99.Transport
