module

public import Gromov.CurvedNonlinear.Remaining.LossCriterion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent

open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {u v : Vec n q}

abbrev relations (n q : ℕ) := (Graded.leading n q).restrictScalars (Pol n q)

lemma coeff_smul (c : Pol n q) (w : Vec n q) : c • w = (C c : Symb n q) • w := by
  funext s
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,MvPolynomial.smul_eq_C_mul]

def invisible (P : Ideal (Pol n q)) : Submodule (Pol n q) (Vec n q) where
  carrier := {u | zeroOver P u}
  zero_mem' := fun _ => P.zero_mem
  add_mem' := by
    intro x y hx hy j
    rw [entry,Pi.add_apply,AddMonoidAlgebra.coeff_add,add_apply]
    exact P.add_mem (hx j) (hy j)
  smul_mem' := by
    intro c x hx j
    rw [coeff_smul,exchange_entry]
    exact P.mul_mem_left c (hx j)

def discard (hp : P.IsPrime) :=
  sat (relations n q ⊔ invisible (core (horizontal q) P)) hp

lemma discarded (hp : P.IsPrime) : v ∉ discard hp ↔ survives P v := by
  constructor
  · intro hn c hc w hw hv
    apply hn
    refine ⟨c,hc,Submodule.mem_sup.mpr ⟨w,hw,_,hv,?_⟩⟩
    rw [add_sub_cancel,coeff_smul]
  rintro h ⟨c,hc,he⟩
  obtain ⟨w,hw,z,hz,hh⟩ := Submodule.mem_sup.mp he
  apply h c hc w hw
  rw [← coeff_smul,← hh,add_sub_cancel_left]
  exact hz

lemma lift_relation (x : relations n q) : ∃ w, Graded.Pair x.val w := x.property

def value (hp : P.IsPrime) (x : relations n q) : Vec n q ⧸ discard hp :=
  (discard hp).mkQ (lift_relation x).choose

lemma value_eq (hp : P.IsPrime) (x : relations n q) (h : Graded.Pair x.val v) :
    value hp x = (discard hp).mkQ v := by
  rw [value,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have hh := (lift_relation x).choose_spec.sub h
  rw [sub_self] at hh
  exact le_sat _ hp (Submodule.mem_sup_left hh.drop)

def correction (hp : P.IsPrime) :
    relations n q →ₗ[Pol n q] (Vec n q ⧸ discard hp) where
  toFun := value hp
  map_add' x y := by
    have hx := (lift_relation x).choose_spec
    have hy := (lift_relation y).choose_spec
    rw [value_eq hp (x+y) (hx.add hy),map_add,value_eq hp x hx,value_eq hp y hy]
  map_smul' c x := by
    have hx := (lift_relation x).choose_spec
    have hh : Graded.Pair (c • x).val (c • (lift_relation x).choose) := by
      rw [Submodule.coe_smul_of_tower,coeff_smul,coeff_smul]
      exact hx.const c
    rw [value_eq hp (c • x) hh,value_eq hp x hx,map_smul,RingHom.id_apply]

abbrev dropped (P : Ideal (Pol n q)) := relations n q ⊓ invisible P

def obstructionMap (hp : P.IsPrime) :
    dropped P →ₗ[Pol n q] (Vec n q ⧸ discard hp) :=
  (correction hp).comp (Submodule.inclusion inf_le_left)

lemma obstruction_value (hp : P.IsPrime) (x : dropped P) (h : Graded.Pair x.val v) :
    obstructionMap hp x = (discard hp).mkQ v :=
  value_eq hp (Submodule.inclusion inf_le_left x) h

theorem map_criterion (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) : I n q ≤ P ↔ obstructionMap hp ≠ 0 := by
  constructor
  · intro hi he
    obtain ⟨d,x,y,h,_,_,_,hz,hs⟩ := (polynomial_criterion hn hq hp ht).mp hi
    let a : dropped P := ⟨x,⟨⟨y,h⟩,hz⟩⟩
    have hh := obstruction_value hp a h
    rw [he,LinearMap.zero_apply,eq_comm,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hh
    exact (discarded hp).mpr hs hh
  intro h c hc
  by_contra hn
  apply h
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := show Graded.Lead x.val from x.property.1
  rw [obstruction_value hp x hy,LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨c,hn,Submodule.mem_sup_left ?_⟩
  rw [coeff_smul]
  exact constant_symbol hc y

lemma lower_core {J : Ideal (Pol n q)} (hx : u ∈ J • relations n q) :
    ∃ y ∈ invisible J, Graded.Pair u y := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha x hx
    obtain ⟨y,hy⟩ := show Graded.Lead x from hx
    rw [coeff_smul]
    refine ⟨_,?_,hy.const a⟩
    intro j
    rw [exchange_entry]
    exact J.mul_mem_right _ ha
  · intro x y hx hy
    obtain ⟨v,hv,h⟩ := hx
    obtain ⟨w,hw,g⟩ := hy
    exact ⟨_,Submodule.add_mem _ hv hw,h.add g⟩

theorem primitive (hp : P.IsPrime) (h : Graded.Pair u v) (hv : survives P v) :
    u ∉ sat (core (horizontal q) P • relations n q) hp := by
  rintro ⟨c,hc,he⟩
  rw [coeff_smul] at he
  obtain ⟨y,hy,hg⟩ := lower_core he
  have hh := (h.const c).sub hg
  rw [sub_self] at hh
  apply hv c hc _ hh.drop
  rw [sub_sub_cancel]
  exact hy

theorem stationary_nonflat (hn : 0 < n) (hq : slots n < q)
    (h : Coisotropic.Persistent n q) :
    ∃ u ∈ dropped (Dilation.zeroPrime n q),
      u ∉ sat (Dilation.zeroPrime n q • relations n q) (RingHom.ker_isPrime Dilation.project) := by
  obtain ⟨d,u,v,hp,_,_,_,hu,hv⟩ := (stationary_criterion hn hq).mp h
  have he := le_antisymm core_le (into_core le_rfl (Dilation.zero_stable n q))
  have hh := primitive (P := Dilation.zeroPrime n q) (RingHom.ker_isPrime Dilation.project) hp hv
  rw [he] at hh
  exact ⟨u,⟨⟨v,hp⟩,hu⟩,hh⟩

theorem stationary_map (hn : 0 < n) (hq : slots n < q) :
    Coisotropic.Persistent n q ↔
      obstructionMap (P := Dilation.zeroPrime n q) (RingHom.ker_isPrime Dilation.project) ≠ 0 := by
  rw [Dilation.canonical hn hq (Extension.size hn hq)]
  apply map_criterion hn hq
  rintro ⟨f,t,h,_⟩
  exact (h 0).2.2.1 (Dilation.zero_mobile n q _ _ (h 0).1 _ (h 0).2.1)

theorem vanishing_suffices (h : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q),
    ∀ hp : P.IsPrime, ¬Ambient.Tests P → obstructionMap hp = 0) : Conjecture42 := by
  apply sufficient
  intro n q hq P hp ht hl
  have hn : 0 < n := by have := hq.2; omega
  exact (map_criterion hn hq.1 hp ht).mp (loss_forces hl) (h n q hq P hp ht)

end Gromov.CurvedNonlinear.Characteristic
end
