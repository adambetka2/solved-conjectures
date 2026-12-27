module

public import Gromov.CurvedNonlinear.Tools.MinimalRelation
public import Gromov.CurvedNonlinear.Tools.RankObstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Variation

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

open Relations Matrix

variable {β : Type}

def variations (p : Pol n q →+* K) : Submodule K (Pol n q → K) where
  carrier := {D | Valid p D}
  zero_mem' := ⟨by simp,by simp,by simp⟩
  add_mem' := by
    rintro D E ⟨hD,hD',hd⟩ ⟨hE,hE',he⟩
    refine ⟨fun a b => ?_,fun a b => ?_,fun a ha => ?_⟩
    · simp only [Pi.add_apply,hD,hE]
      ring
    · simp only [Pi.add_apply,hD',hE']
      ring
    · simp [hd _ ha,he _ ha]
  smul_mem' := by
    rintro c D ⟨hD,hD',hd⟩
    refine ⟨fun a b => ?_,fun a b => ?_,fun a ha => ?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,hD]
      ring
    · simp only [Pi.smul_apply,smul_eq_mul,hD']
      ring
    · simp [hd _ ha]

structure Contact (p : Pol n q →+* K) where
  cols : Type
  coords : Type
  [finite : Fintype cols]
  matrix : coords → cols → Pol n q
  relation : cols → K
  vanishes : annihilates (Relations.change p matrix) relation

attribute [instance] Contact.finite

def differential (c : Contact p) : variations p →ₗ[K] (c.coords → K) where
  toFun D j := ∑ i, D.val (c.matrix j i) * c.relation i
  map_add' a b := by funext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by funext j; simp [Finset.mul_sum,mul_assoc]

def columnSpace (c : Contact p) : Submodule K (c.coords → K) :=
  LinearMap.range (Matrix.of (Relations.change p c.matrix)).mulVecLin

def normal (c : Contact p) := (columnSpace c).mkQ.comp (differential c)

def joint (C : β → Contact p) := LinearMap.pi fun i => normal (C i)

theorem tangent (c : Contact p) {D : variations p} (δ : Derivation ℚ K K)
    (he : ∀ a, δ (p a) = D.val a) : normal c D = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨fun i => -δ (c.relation i),?_⟩
  funext j
  have hh := congrArg δ (c.vanishes j)
  simp only [dotProduct,Relations.change,map_sum,Derivation.leibniz,he,smul_eq_mul,
    Finset.sum_add_distrib,map_zero] at hh
  change (∑ i, p (c.matrix j i) * -δ (c.relation i)) =
    ∑ i, D.val (c.matrix j i) * c.relation i
  simp only [mul_neg,Finset.sum_neg_distrib]
  rw [neg_eq_iff_add_eq_zero]
  convert hh using 1
  simp only [mul_comm]

theorem common_bound (ht : ¬Ambient.Tests (RingHom.ker p)) :
    ∃ B : variations p →ₗ[K] (Fin n → K), ∀ c : Contact p,
      LinearMap.ker B ≤ LinearMap.ker (normal c) := by
  obtain ⟨f,hf⟩ := control p ht
  let B : variations p →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (LinearMap.proj (f i)).comp (variations p).subtype
  refine ⟨B,fun c D hD => ?_⟩
  have hh : ∀ i, D.val (f i) = 0 := fun i => congrFun (LinearMap.mem_ker.mp hD) i
  obtain ⟨δ,he⟩ := Ambient.descend p D.property (hf D.val D.property hh)
  exact tangent c δ he

theorem factor (ht : ¬Ambient.Tests (RingHom.ker p)) :
    ∃ B : variations p →ₗ[K] (Fin n → K), ∀ (β : Type) (C : β → Contact p),
      ∃ L : (Fin n → K) →ₗ[K] (∀ i, ((C i).coords → K) ⧸ columnSpace (C i)), joint C = L.comp B := by
  obtain ⟨B,hB⟩ := common_bound ht
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict B.range_rangeRestrict
  refine ⟨B,fun β C => ?_⟩
  obtain ⟨L,hL⟩ := ((joint C).comp s).exists_extend
  refine ⟨L,?_⟩
  apply LinearMap.ext
  intro D
  have he : s (B.rangeRestrict D) - D ∈ LinearMap.ker B := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hs (B.rangeRestrict D))
  have hg : joint C (s (B.rangeRestrict D) - D) = 0 := funext fun i =>
    LinearMap.mem_ker.mp (hB (C i) he)
  rw [map_sub,sub_eq_zero] at hg
  exact hg.symm.trans (DFunLike.congr_fun hL (B.rangeRestrict D)).symm

theorem finite (ht : ¬Ambient.Tests (RingHom.ker p)) (C : β → Contact p) :
    Module.Finite K (LinearMap.range (joint C)) := by
  obtain ⟨B,hB⟩ := factor ht
  obtain ⟨L,he⟩ := hB β C
  rw [he,LinearMap.range_comp]
  infer_instance

theorem upper (ht : ¬Ambient.Tests (RingHom.ker p)) (C : β → Contact p) :
    Module.finrank K (LinearMap.range (joint C)) ≤ n := by
  obtain ⟨B,hB⟩ := common_bound ht
  have he : LinearMap.ker B ≤ LinearMap.ker (joint C) := fun D hD =>
    LinearMap.mem_ker.mpr (funext fun i => LinearMap.mem_ker.mp (hB (C i) hD))
  refine (Frame.projected_rank B _ he).trans ?_
  simpa using Submodule.finrank_le (LinearMap.range B)

theorem mobile_zero (h : Ambient.mobile (RingHom.ker p)) (C : β → Contact p) :
    joint C = 0 := by
  ext D i
  have hh : ∀ a, p a = 0 → D.val a = 0 := by
    intro a ha
    apply D.property.2.2
    exact fun t ht => h _ _ ht _ ha
  obtain ⟨δ,he⟩ := Ambient.descend p D.property hh
  exact tangent (C i) δ he

theorem flat_zero (h : RingHom.ker p = Dilation.zeroPrime n q) (C : β → Contact p) :
    joint C = 0 :=
  mobile_zero (h.symm ▸ Dilation.zero_mobile n q) C

def forShifts {ι : Type} [Fintype ι] {E : ι → equation n q}
    {T : Finset (Fin n →₀ ℕ)} {α : Type} [Fintype α] {u : α → ι × ↥T} {z : α → K}
    (h : annihilates (Relations.change p (restrictColumns (shifts (Frame.principal E) T) u)) z) :
    Contact p where
  cols := α
  coords := SymSlot n × (Fin n →₀ ℕ)
  matrix := restrictColumns (shifts (Frame.principal E) T) u
  relation := z
  vanishes := h

end Gromov.CurvedNonlinear.Characteristic.Variation
end
