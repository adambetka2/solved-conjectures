module

public import Gromov.CurvedNonlinear.Tools.CommutatorTrace
public import Gromov.CurvedNonlinear.Tools.EigenDerivative
public import Gromov.CurvedNonlinear.Tools.LongProduct

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix IsLocalRing
open scoped Classical

variable {n q d : ℕ} {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {V : ValuationSubring K}
    {R : RowFrame p E W d}

def controlledD.onRing (h : controlledD E V) (i : Fin n) (x : V) : V :=
  ⟨E i x,h.integral x.property i⟩

structure Reduction (h : controlledD E V) (F : Type) [Field F] [CharZero F] where
  π : V →+* F
  δ : Fin n → Derivation ℚ F F
  zero : ∀ x : V, π x = 0 ↔ V.valuation x < 1
  diff : ∀ i x, δ i (π x) = π (h.onRing i x)

theorem reduction_exists (h : controlledD E V) (u : Pol n q →+* V) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L),
      Nonempty (Reduction h L) := by
  let L := AlgebraicClosure (ResidueField V)
  let r := algebraMap (ResidueField V) L
  let π := r.comp (residue V)
  let : Algebra ℚ V := (u.comp (algebraMap ℚ _)).toAlgebra
  have : CharZero L :=
    (RingHom.charZero_iff (π.comp (algebraMap ℚ _)).injective).mp inferInstance
  have hz (x : V) : π x = 0 ↔ V.valuation x < 1 := by
    rw [RingHom.comp_apply,map_eq_zero_iff r r.injective,residue_eq_zero_iff,
      V.valuation_lt_one_iff]
  let j := V.toSubring.subtype
  choose D hD using fun i => pull_derivation j V.toSubring.subtype_injective (E i)
    (fun x => ⟨h.onRing i x,rfl⟩)
  have he (i) (x : V) : D i x = h.onRing i x :=
    V.toSubring.subtype_injective (hD i x)
  have hs (i) (x : V) (hx : π x = 0) : π (D i x) = 0 := by
    rw [he,hz]
    exact (h i _).trans_lt ((hz _).mp hx)
  choose δ hδ using fun i => Conormal.extend (p := π) (D i) (hs i)
  exact ⟨L,inferInstance,this,inferInstance,⟨⟨π,δ,hz,fun i x => by rw [hδ,he]⟩⟩⟩

variable {h : controlledD E V} (G : Reduction h F)

def Balance.mat (B : Balance R V) (h : controlledD E V) (i : Fin n) : Square d V :=
  Matrix.of fun j k => ⟨scaledMatrix R B.t i j k,B.entries h i j k⟩

def Balance.col (B : Balance R V) (h : controlledD E V) (u : Term n) : Column d V :=
  fun j => ⟨scaledWord R B.t u j,B.all_words h u j⟩

def Balance.log (B : Balance R V) (h : controlledD E V) (i : Fin n) : V :=
  ⟨logarithmic E B.t i,logarithmic_integral h B.nonzero i⟩

def Balance.factor (B : Balance R V) : V := ⟨B.t,B.scalar⟩

def integralRate (h : controlledD E V) (i : Fin n) (a : V) (A : Square d V) :=
  A.map (h.onRing i) - a • A

lemma Reduction.rate (i : Fin n) (a : V) (A : Square d V) :
    G.π.mapMatrix (integralRate h i a A) =
      Simple.rate (G.δ i) (G.π a) (G.π.mapMatrix A) := by
  ext j k
  simp [integralRate,Simple.rate,matrixD_apply,G.diff]

lemma coe_rate (h : controlledD E V) (i : Fin n) (a : V) (A : Square d V) :
    V.toSubring.subtype.mapMatrix (integralRate h i a A) =
      rate (E i) a (V.toSubring.subtype.mapMatrix A) := by
  rw [integralRate,map_sub,mapMatrix_smul]
  rfl

lemma integral_flat (B : Balance R V) (h : controlledD E V) (hc : Commutes E)
    (i j : Fin n) :
    B.mat h i * B.mat h j - B.mat h j * B.mat h i = B.factor •
      (integralRate h j (B.log h j) (B.mat h i) - integralRate h i (B.log h i) (B.mat h j)) := by
  have hh : Function.Injective (V.toSubring.subtype.mapMatrix (m := Fin d)) :=
    Matrix.map_injective V.toSubring.subtype_injective
  apply hh
  rw [map_sub,map_mul,map_mul,mapMatrix_smul,map_sub,coe_rate,coe_rate]
  exact scaled_flat R hc B.nonzero i j

def Reduction.C (G : Reduction h F) (B : Balance R V) (i : Fin n) :=
  G.π.mapMatrix (B.mat h i)

def Reduction.Z (G : Reduction h F) (B : Balance R V) (u : Term n) :=
  G.π ∘ B.col h u

theorem Reduction.traces (B : Balance R V) (hc : Commutes E) (hs : V.valuation B.t < 1) :
    traceCondition G.δ (G.π ∘ B.log h) (G.C B) := by
  have hz : G.π B.factor = 0 := (G.zero _).mpr hs
  have hn : B.factor ≠ 0 := fun hh => B.nonzero (congrArg Subtype.val hh)
  intro i j
  have ht := integral_flat B h hc i j
  refine ⟨residue_commute ht hz,fun a b => ?_⟩
  have hh := residue_trace hn ht hz a b
  rw [map_sub,G.rate,G.rate] at hh
  exact hh

lemma Reduction.axes (B : Balance R V) (j : Fin d) : G.Z B (B.S j) = Pi.single j 1 := by
  have he : B.col h (B.S j) = Pi.single j 1 := by
    funext k
    apply Subtype.ext
    change scaledWord R B.t (B.S j) k = _
    rw [B.axes]
    by_cases hk : k = j <;> simp [hk]
  unfold Z
  rw [he]
  ext i
  simp [Pi.single_apply,apply_ite G.π]

lemma integral_step (B : Balance R V) (h : controlledD E V) (i : Fin n) (u : Term n) (j : Fin d) :
    B.col h (advance i u) j = B.factor * h.onRing i (B.col h u j) +
      (∑ k, B.mat h i j k * B.col h u k) -
        (height u:V) * h.onRing i B.factor * B.col h u j := by
  apply V.toSubring.subtype_injective
  simp only [map_add,map_sub,map_sum,map_mul,map_natCast]
  exact congrFun (scaled_step R B.t u i) j

lemma Reduction.step (B : Balance R V) (hs : V.valuation B.t < 1)
    (i : Fin n) (u : Term n) :
    G.Z B (advance i u) = G.C B i *ᵥ G.Z B u := by
  have hz : G.π B.factor = 0 := (G.zero _).mpr hs
  have hd : G.π (h.onRing i B.factor) = 0 := (G.zero _).mpr ((h i _).trans_lt hs)
  ext j
  rw [Z,Function.comp_apply,integral_step]
  simp only [map_add,map_mul,map_sum,map_sub,hz,hd,mul_zero,zero_mul,zero_add,sub_zero]
  rfl

theorem Reduction.eigen [IsAlgClosed F] (B : Balance R V) (hc : Commutes E)
    (hs : V.valuation B.t < 1) :
    ∃ (v : Column d F) (ξ : Fin n → F), v ≠ 0 ∧ ξ ≠ 0 ∧
      (∀ i, v ᵥ* G.C B i = ξ i • v) ∧ frobenius G.δ ξ := by
  have ht := G.traces B hc hs
  obtain ⟨u,j,hu,hj⟩ := B.active hs
  have hz : G.Z B u j ≠ 0 := fun h' => hj.not_lt ((G.zero _).mp h')
  obtain ⟨v,ξ,hv,hξ,hv'⟩ := long_word (fun i k => (ht i k).1)
    (G.step B hs) (B.order.trans_eq hu.symm) hz
  exact ⟨v,ξ,hv,hξ,hv',eigen_frobenius ht hv hv'⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
