module

public import WeakMitter.LinearWeights
public import WeakMitter.Radical

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace WeakMitter

open LieAlgebra

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] {e h f : G}

variable {n m : ℕ}

def Model.observation (S : Model n m) (j : Fin m) : S.algebra :=
  ⟨_, S.obs_mem j⟩

theorem Model.generated (S : Model n m) (U : LieSubalgebra ℝ S.algebra)
    (hL : S.generator ∈ U) (hobs : ∀ j, S.observation j ∈ U) (x : S.algebra) : x ∈ U := by
  obtain ⟨x, hx⟩ := x
  refine LieSubalgebra.lieSpan_induction ℝ
    (p := fun v hv => (⟨v, hv⟩ : S.algebra) ∈ U) ?_ U.zero_mem ?_ ?_ ?_ hx
  · intro v hv
    rcases hv with rfl | ⟨j, rfl⟩
    · exact hL
    · exact hobs j
  · exact fun _ _ _ _ ha hb => U.add_mem ha hb
  · exact fun t _ _ ha => U.smul_mem t ha
  · exact fun _ _ _ _ ha hb => U.lie_mem ha hb

def relativeCentralizer (I : LieIdeal ℝ G) (V : G → Prop) : LieSubalgebra ℝ G where
  carrier := {a | ∀ v, V v → ⁅a, v⁆ ∈ I}
  zero_mem' := by
    intro v _
    rw [zero_lie]
    exact I.zero_mem
  add_mem' := by
    intro a b ha hb v hv
    rw [add_lie]
    exact I.add_mem (ha v hv) (hb v hv)
  smul_mem' := by
    intro c a ha v hv
    rw [smul_lie]
    exact I.toSubmodule.smul_mem c (ha v hv)
  lie_mem' := by
    intro a b ha hb v hv
    rw [lie_lie]
    exact I.sub_mem (I.lie_mem (hb v hv)) (I.lie_mem (ha v hv))

def normalizerWith (A : LieSubalgebra ℝ G) (L : G) : LieSubalgebra ℝ G where
  carrier := {x | ⁅x, L⁆ ∈ A ∧ ∀ a ∈ A, ⁅x, a⁆ ∈ A}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [add_lie]; exact A.add_mem ha hb,
      fun v hv => by rw [add_lie]; exact A.add_mem (ha' v hv) (hb' v hv)⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨by rw [smul_lie]; exact A.smul_mem c ha,
      fun v hv => by rw [smul_lie]; exact A.smul_mem c (ha' v hv)⟩
  lie_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [lie_lie]; exact A.sub_mem (ha' _ hb) (hb' _ ha),
      fun v hv => by rw [lie_lie]; exact A.sub_mem (ha' _ (hb' v hv)) (hb' _ (ha' v hv))⟩

theorem Model.generated_centralizer (S : Model n m) (I : LieIdeal ℝ S.algebra)
    (V : S.algebra → Prop) (C : S.algebra) (hC : ∀ v, V v → V ⁅C, v⁆ ∨ ⁅C, v⁆ = 0)
    (hL : ∀ a ∈ relativeCentralizer I V, ⁅a, S.generator - C⁆ ∈ I)
    (hobs : ∀ j, S.observation j ∈ relativeCentralizer I V)
    {e : S.algebra} (he : V e) (hd : ⁅⁅S.generator, e⁆, e⁆ = (2 : ℝ) • e) : e ∈ I := by
  let A := relativeCentralizer I V
  have stable : ∀ a ∈ A, ⁅S.generator, a⁆ ∈ A := by
    intro a ha
    have hc : ⁅C, a⁆ ∈ A := by
      intro v hv
      rw [lie_lie]
      refine I.sub_mem (I.lie_mem (ha v hv)) ?_
      rcases hC v hv with h | h
      · exact ha _ h
      · rw [h, lie_zero]
        exact I.zero_mem
    have hd' : ⁅a, S.generator - C⁆ ∈ A := by
      intro v _
      rw [← lie_skew]
      exact I.neg_mem (I.lie_mem (hL a ha))
    have hx := A.sub_mem hc hd'
    rw [lie_sub, ← lie_skew a S.generator, ← lie_skew a C] at hx
    convert hx using 1
    abel
  have HL : S.generator ∈ normalizerWith A S.generator :=
    ⟨by rw [lie_self]; exact A.zero_mem, stable⟩
  have HO (j) : S.observation j ∈ normalizerWith A S.generator :=
    ⟨by rw [← lie_skew]; exact A.neg_mem (stable _ (hobs j)), fun _ hb => A.lie_mem (hobs j) hb⟩
  have key : ⁅e, S.generator⁆ ∈ A := (S.generated _ HL HO e).1
  have key' : ⁅S.generator, e⁆ ∈ A := by rw [← lie_skew]; exact A.neg_mem key
  have h := key' e he
  rw [hd] at h
  exact (I.toSubmodule.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp h

end WeakMitter
