module

public import WeakMitter.Phase

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


def Family (A : ℝ → Phase n) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ × Point n × Point n => A u.1 u.2.1 u.2.2)

variable {A B : ℝ → Phase n}

theorem Family.regular (ha : Family A) (t : ℝ) : Regular (A t) := by
  unfold Family at ha
  exact ha.comp ((contDiff_const (c := t)).prodMk contDiff_id)

theorem Family.at_point (ha : Family A) (x p : Point n) : Continuous (fun t => A t x p) := by
  unfold Family at ha
  exact ha.continuous.comp (continuous_id.prodMk (continuous_const (y := (x, p))))

theorem Family.const {A : Phase n} (ha : Regular A) : Family (fun _ => A) := by
  unfold Regular at ha
  exact ha.comp contDiff_snd

theorem Family.dx' (ha : Family A) (i : Fin n) : Family (fun t => dx i (A t)) := by
  let f := fun (u : ℝ × Point n × Point n) (y : Point n) => A u.1 y u.2.2
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) := by
    unfold Family at ha
    exact ha.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
  have hd := hf.fderiv (n := ∞) contDiff_snd.fst (by simp)
  exact hd.clm_apply contDiff_const

theorem Family.dp' (ha : Family A) (i : Fin n) : Family (fun t => dp i (A t)) := by
  let f := fun (u : ℝ × Point n × Point n) (p : Point n) => A u.1 u.2.1 p
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) := by
    unfold Family at ha
    exact ha.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
  have hd := hf.fderiv (n := ∞) contDiff_snd.snd (by simp)
  exact hd.clm_apply contDiff_const

theorem Family.transport' (ha : Family A) (s : Block n) :
    Family (fun t => transport s (A t)) := by
  unfold Family transport
  exact ContDiff.sum fun i _ =>
    ((contDiff_coord i).comp contDiff_snd.snd).mul (ha.dx' i)

theorem Family.shear' (ha : Family A) (s : Block n) :
    Family (fun t => shear s (A t)) := by
  unfold Family shear
  exact ContDiff.sum fun i _ =>
    ((contDiff_coord i).comp contDiff_snd.fst).mul (ha.dp' i)

theorem Family.bracket (ha : Family A) (hb : Family B) (s : Block n) :
    Family (fun t => bracketOn s (A t) (B t)) := by
  unfold Family bracketOn
  exact ContDiff.sum fun i _ => (ContDiff.mul (ha.dp' i) (hb.dx' i)).sub
    (ContDiff.mul (ha.dx' i) (hb.dp' i))

theorem Regular.dx' {A : Phase n} (ha : Regular A) (i : Fin n) : Regular (dx i A) :=
  ((Family.const ha).dx' i).regular 0

theorem Regular.dp' {A : Phase n} (ha : Regular A) (i : Fin n) : Regular (dp i A) :=
  ((Family.const ha).dp' i).regular 0

theorem Regular.transport' {A : Phase n} (ha : Regular A) (s : Block n) :
    Regular (transport s A) :=
  ((Family.const ha).transport' s).regular 0

end WeakMitter
