module

public import Conway99.SquareSyzygyPencil

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

variable {P W S : Type*} [AddCommGroup P] [Module ℚ P] [FiniteDimensional ℚ P]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup S] [Module ℚ S]

noncomputable def squareSyzygyExchange (B : S →ₗ[ℚ] P →ₗ[ℚ] W)
    (b : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) : P →ₗ[ℚ] S → S → P → ℚ where
  toFun x u v y := b (B v x) (B u y) - b (B u x) (B v y)
  map_add' x y := by
    funext u v z
    simp only [map_add,LinearMap.add_apply,Pi.add_apply]
    ring
  map_smul' c x := by
    funext u v z
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

variable {B : S →ₗ[ℚ] P →ₗ[ℚ] W} {b : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {u : S}

lemma squareSyzygy_exchange_zero (p : SquareSyzygyRegular B u)
    (z : ∀ a, b a a = 0 → a = 0) {x : P} (d : B u x = 0)
    (q : ∀ v y, b (B v x) (B u y) = b (B u x) (B v y)) :
    ∀ v, B v x = 0 := by
  intro v
  obtain ⟨y,e⟩ := p.image d v
  apply z
  have t := q v y
  rwa [e,d,map_zero,LinearMap.zero_apply] at t

theorem squareSyzygy_exchange_injective (p : SquareSyzygyRegular B u)
    (z : ∀ a, b a a = 0 → a = 0) (s : ∀ x, (∀ v, B v x = 0) → x = 0) :
    Function.Injective ((B u).domRestrict (squareSyzygyExchange B b).ker) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x d
  apply Subtype.ext
  apply s x.val
  refine squareSyzygy_exchange_zero p z d (fun v y => ?_)
  have l := congrFun (congrFun (congrFun (LinearMap.mem_ker.mp x.property) u) v) y
  exact sub_eq_zero.mp l

theorem squareSyzygy_exchange_rank [FiniteDimensional ℚ W]
    (z : ∀ a, b a a = 0 → a = 0) (s : ∀ x, (∀ v, B v x = 0) → x = 0) :
    finrank ℚ P ≤ finrank ℚ W + finrank ℚ (squareSyzygyExchange B b).range := by
  obtain ⟨u,p⟩ := squareSyzygy_exists_regular B
  have e := LinearMap.finrank_le_finrank_of_injective (squareSyzygy_exchange_injective p z s)
  have f := (squareSyzygyExchange B b).finrank_range_add_finrank_ker
  omega

end Conway99.Correspondence
