module

public import Conway99.BinaryIncidence

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity

variable {V M : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [AddCommGroup M] {c : V → M}

def TriangleZero (G : SimpleGraph V) (c : V → M) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0

lemma TriangleZero.star (p : TriangleZero G c) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ y, edge G x y • c y = (-7 : ℤ) • c x := by
  obtain ⟨r⟩ := any_chart h x
  have s (i : Axis.Node) : c (r.pt i true) + c (r.pt i false) = -c x := by
    have := p (r.touch i true) (r.touch i false) (r.flip i true)
    rw [add_assoc] at this
    exact eq_neg_of_add_eq_zero_right this
  simp only [edge,ite_smul,one_smul,zero_smul,← sum_filter]
  rw [show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp, r.star_sum]
  simp only [s,sum_const,card_univ,show Fintype.card Axis.Node = 7 by decide]
  abel

lemma TriangleZero.thirty (p : TriangleZero G c) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (30 : ℤ) • c x = (2 : ℤ) • ∑ y, c y := by
  have E : (49 : ℤ) • c x = ∑ y, (∑ z, edge G z x * edge G z y) • c y := by
    simp_rw [sum_smul,mul_smul]
    rw [sum_comm]
    simp_rw [← smul_sum,p.star h]
    rw [show (49 : ℤ) = -7 * -7 by decide,mul_smul,← p.star h x,smul_sum]
    exact sum_congr rfl fun z _ => by rw [Rigidity.symm (G := G) z x, smul_comm]
  simp_rw [pair h,sub_smul,add_smul,ite_smul,zero_smul] at E
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← smul_sum,p.star h] at E
  calc
    _ = (49 : ℤ) • c x - (12 : ℤ) • c x + (-7 : ℤ) • c x := by abel
    _ = _ := by rw [E]; abel

theorem TriangleZero.exponent (p : TriangleZero G c) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    (90 : ℤ) • c x = 0 := by
  obtain ⟨r⟩ := any_chart h x
  have e := congrArg (fun m : M => (30 : ℤ) • m)
    (p (r.touch 0 true) (r.touch 0 false) (r.flip 0 true))
  simp only [smul_add,p.thirty h,smul_zero] at e
  rw [show (90 : ℤ) = 30 + 30 + 30 by decide,add_smul,add_smul,p.thirty h]
  exact e


def twiceBit (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 2

lemma twiceBit_triangle : ∀ a b d : ZMod 2,
    twiceBit a + twiceBit b + twiceBit d = 0 ↔ b + d = a := by
  unfold twiceBit
  decide

theorem mod_four_kernel (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 4) :
    TriangleZero G f ↔ ∃! b : binaryCode G, f = twiceBit ∘ b.val := by
  have inj : Function.Injective twiceBit := by
    unfold Function.Injective twiceBit
    decide
  constructor
  · intro p
    have e : ∀ z : ZMod 4, (90 : ℤ) • z = 0 → ∃ d : ZMod 2, z = twiceBit d := by
      simp only [zsmul_eq_mul]
      norm_num
      unfold twiceBit
      decide
    choose b hb using fun x => e (f x) (p.exponent h x)
    have w : b ∈ binaryCode G := by
      apply in_code.mpr
      intro x y z u v t
      apply (twiceBit_triangle _ _ _).mp
      rw [← hb,← hb,← hb]
      exact p u v t
    refine ⟨⟨b,w⟩,funext hb,?_⟩
    intro d hd
    apply Subtype.ext
    funext x
    exact inj ((congrFun hd x).symm.trans (hb x))
  · rintro ⟨b,rfl,_⟩ x y z u v t
    exact (twiceBit_triangle _ _ _).mpr (in_code.mp b.property u v t)

theorem no_binary_lift (h : G.IsSRGWith 99 14 1 2) (f : V → ZMod 4)
    (p : TriangleZero G f) (x : V) :
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f x) = 0 := by
  obtain ⟨b,rfl,_⟩ := (mod_four_kernel h f).mp p
  have e : ∀ a : ZMod 2, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (twiceBit a) = 0 := by
    unfold twiceBit
    decide
  exact e _


end Conway99.Cells
