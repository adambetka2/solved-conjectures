module

public import Gromov.CurvedNonlinear.Remaining.JetScaling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Specialization

open IsLocalRing

variable {ι K : Type} [Field K] (V : ValuationSubring K)

def pure (K : Type) [Field K] [DecidableEq ι] (j : ι) : Bool × ι → K :=
  fun p => if p = (true,j) then 1 else 0

theorem shift_loss [DecidableEq ι] {A : Submodule K (Bool × ι → K)}
    (d : ι → ℕ) {i j : ι} (h : d i + 2 < d j)
    (hc : ∀ x ∈ A, x (true,i) = x (false,j)) (hp : pure K j ∈ A)
    {t : V} (ht : t ≠ 0) (hz : residue V t = 0) :
    let B := reduction V (A.map (zoom (pairWeight d) (t : K)))
    B.map (shift (ResidueField V) ι) ≠ B ⊓ LinearMap.ker (shift (ResidueField V) ι) := by
  intro B
  have ht' : (t : K) ≠ 0 := fun e => ht (Subtype.ext e)
  have he (u) (hu : u ∈ B) : u (false,j) = 0 := by
    obtain ⟨x,⟨y,hy,ey⟩,e⟩ := hu
    have H : x (false,j) = t ^ (d j - (d i + 2)) * x (true,i) := by
      apply Subtype.ext
      change (x (false,j) : K) = (t : K) ^ (d j - (d i + 2)) * (x (true,i) : K)
      rw [← congrFun ey (false,j),← congrFun ey (true,i)]
      change (t : K) ^ d j * y (false,j) =
        (t : K) ^ (d j - (d i + 2)) * ((t : K) ^ (d i + 2) * y (true,i))
      rw [hc _ hy,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
    rw [← e,H,map_mul,map_pow,hz,zero_pow (by omega),zero_mul]
  have hv : pure (ResidueField V) j ∈ B := by
    refine ⟨fun p => if p = (true,j) then 1 else 0,
      ⟨_,A.smul_mem ((t : K) ^ (d j + 2))⁻¹ hp,?_⟩,?_⟩
    · funext p
      by_cases hh : p = (true,j)
      · subst p
        simp [zoom,pairWeight,pure,ht']
      · simp [zoom,pure,hh]
    · intro p
      simp [pure,apply_ite]
  intro eq
  have hk : pure (ResidueField V) j ∈ LinearMap.ker (shift (ResidueField V) ι) := by
    rw [shift_kernel]
    rintro ⟨b,i⟩ (rfl : b = false)
    simp [pure]
  obtain ⟨u,hu,eu⟩ := eq.ge (show _ ∈ B ⊓ LinearMap.ker (shift (ResidueField V) ι)
    from ⟨hv,hk⟩)
  have H := congrFun eu (true,j)
  simp [shift,pure,he u hu] at H

variable {m n : ℕ}

def relation (K : Type) [Field K] (m n : ℕ) :
    Submodule K (Bool × Fin n → K) where
  carrier := {x | (∀ i : Fin n, i.val < m → x (false,i) = 0) ∧
    ∀ i j : Fin n, i.val < m → j.val = i.val + m → x (true,i) = x (false,j)}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun i hi => by simp [hx i hi,hy i hi],
      fun i j hi hj => by simp [hx' i j hi hj,hy' i j hi hj]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨fun i hi => by simp [hx i hi],fun i j hi hj => by simp [hx' i j hi hj]⟩

theorem relation_exact (K : Type) [Field K] (hn : 2*m ≤ n) :
    (relation K m n).map (shift K (Fin n)) =
      relation K m n ⊓ LinearMap.ker (shift K (Fin n)) := by
  rw [shift_kernel]
  ext u
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    refine ⟨⟨fun _ _ => rfl,fun i _ hi _ => hx i hi⟩,?_⟩
    rintro ⟨b,i⟩ (rfl : b = false)
    rfl
  · rintro ⟨⟨_,hu⟩,hv⟩
    have hz (i : Fin n) : u (false,i) = 0 := hv _ rfl
    let x := fun p : Bool × Fin n => if p.1 then
      if h : p.2.val + m < n then u (true,⟨p.2.val + m,h⟩) else 0
      else u (true,p.2)
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · intro i hi
      let j : Fin n := ⟨i.val + m,by omega⟩
      exact (hu i j hi rfl).trans (hz j)
    · intro i j _ hj
      have hh : i.val + m < n := by omega
      simp [x,hh,show (⟨i.val + m,hh⟩ : Fin n) = j from Fin.ext hj.symm]
    · funext p
      rcases p with ⟨b,i⟩
      cases b
      · exact (hz i).symm
      · rfl

theorem relation_loss (hm : 2 < m) (hn : 2*m ≤ n)
    {t : V} (ht : t ≠ 0) (hz : residue V t = 0) :
    let B := reduction V ((relation K m n).map (zoom (pairWeight Fin.val) (t : K)))
    B.map (shift (ResidueField V) (Fin n)) ≠
      B ⊓ LinearMap.ker (shift (ResidueField V) (Fin n)) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨m,by omega⟩
  apply shift_loss V Fin.val (i := i) (j := j) (by simp [i,j,hm]) _ _ ht hz
  · exact fun x hx => hx.2 i j (by simp [i]; omega) (by simp [i,j])
  · refine ⟨fun k _ => by simp [pure],?_⟩
    intro k l hk _
    have hne : k ≠ j := fun e => hk.ne (congrArg Fin.val e)
    simp [pure,hne]

end Gromov.CurvedNonlinear.Specialization
