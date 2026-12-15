import Rule30.DoubleTapeProbeSweepCost

/-! A single stream of physical bits suffices. The head moves by
at most one ray per visit even across consecutive sweeps.
No sample beyond the declared window affects the returned date. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def track (w t : Nat) := head w (t%span w)
def line (z : Memory) (w t : Nat) := (advance z t).cells (track w t)
def dateBit (t w d : Nat) :=
  let n := 256*(t+d)
  run (init true).cells n (track w d+n)

variable {z : Memory} {f g : Nat → Bool} {w i : Nat}

theorem track.speed (w t : Nat) :
    track w t-1≤track w (t+1) ∧ track w (t+1)≤track w t+1 := by
  have l := Nat.mod_lt t (show 0<span w by unfold span;omega)
  rw [track,track,←Nat.mod_add_mod]
  by_cases e : t%span w+1<span w
  · rw [Nat.mod_eq_of_lt e]
    exact head.speed ..
  have q : t%span w=block w := by unfold span at l e ⊢;omega
  rw [q,show block w+1=span w from rfl,Nat.mod_self,(head.home w).1,(head.home w).2]
  omega

theorem line.run (t w : Nat) : line (Mirror.start t) w=dateBit t w := by
  funext d
  rw [line,Mirror.start,←advance.add]
  rfl

theorem fold.prefix (l : i≤far (w+1)) (h : ∀ t<span (w+1), f t=g t) :
    fold f w i=fold g w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have p : radix w<radix (w+1) := by have := radix.min w;rw [radix.double];omega
    have v := (slot.inside l p).1
    have m : slotTime (w+1) i+radix w<span (w+1) := Nat.lt_succ_of_lt v
    simp only [fold,ih (by omega),h _ m,h (slotTime (w+1) i) (by omega)]

theorem pulse.prefix (h : ∀ t<span w, f t=g t) : pulse f w=pulse g w := by
  have r : radix w*3<span w := by
    unfold span block
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  unfold pulse
  rw [h _ r,h (radix w) (by omega),h 0 (by omega)]
  cases w with
  | zero => rfl
  | succ w => simp only [fold.prefix (Nat.le_refl _) h]

def collect (f : Nat → Bool) (w : Nat) : Nat → Option Nat
  | 0 => none
  | i+1 =>
    match collect f w i with
    | some u => some u
    | none => if pulse (fun t => f (span w*i+t)) w then some i else none

theorem collect.prefix (h : ∀ t<span w*i, f t=g t) :
    collect f w i=collect g w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ] at h
    rw [collect,collect,ih (fun t r => h t (by omega))]
    rw [pulse.prefix (g:=fun t => g (span w*i+t)) (fun t r => h _ (by omega))]

theorem collect.read (z : Memory) (w i : Nat) :
    collect (line z w) w i=latch z w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [collect,latch,ih,sample]
    have e : pulse (fun t => line z w (span w*i+t)) w=
        pulse (bit (advance z (span w*i)) w) w := by
      apply pulse.prefix
      intro t l
      rw [line,track,advance.add,Nat.add_comm (span w*i) t,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
      rfl
    rw [e]
    cases latch z w i <;> rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
