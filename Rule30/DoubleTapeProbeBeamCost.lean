import Rule30.DoubleTapeProbeBeamPath

/-! The total number of failed search trials telescopes to the
current depth. This gives a quartic bound for the entire run in
the starting magnitudes plus the instruction count. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

variable {Q : Type} {s : Sensor Q} {c : Two.Config Q} {B t : Nat}

theorem dispatch.cost (a : Ready s t c B) (i : Two.Instr Q) :
    let v := dispatch s t i
    0<v.2 ∧ v.2≤(13+2*distance s t i)*Sweep.limit B := by
  let k := scale s
  let d := distance s t i
  have b : radix k≤Sweep.limit B := a.valid.limit.capacity
  have p : 2*radix k≤Pass.delay (baseRow s t) i ∧ Pass.delay (baseRow s t) i≤9*radix k :=
    Pass.delay.cost (baseRow s t) i
  have e : pad k d=(2*d+4)*radix k := by
    rw [pad,radix.double,Nat.mul_assoc,Nat.mul_add,Nat.mul_comm (radix k)]
  have h := radix.min k
  have u := Nat.mul_le_mul_left (13+2*d) b
  have r : (dispatch s t i).2=Pass.delay (baseRow s t) i+pad k d :=
    (dispatch.bounds a i).2.2.2.2
  change 0<(dispatch s t i).2 ∧ (dispatch s t i).2≤(13+2*d)*Sweep.limit B
  rw [r,e,Nat.add_mul,Nat.add_mul]
  rw [Nat.add_mul,Nat.add_mul] at u
  omega

theorem increasing (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    date p c n<date p c (n+1) := by
  let i := p (observer p c n).state.pc
  exact Nat.lt_add_of_pos_right (dispatch.cost (invariant p c n) i).1

theorem limit.depth (a : Ready s t c B) : s.west≤512*Sweep.limit B := by
  have e := a.depth
  have b : radix (scale s)≤Sweep.limit B := a.valid.limit.capacity
  have d := address.less (scale s)
  rw [radix.double] at d
  omega

theorem charged (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    date p c n≤(1+13*n+2*(observer p c n).west)*Sweep.limit (c.x+c.y+n) := by
  induction n with
  | zero =>
    have r := Within.ready c
    have l : Pass.beginAt c<capacity (encode c).data :=
      fits _ r.spec.2.small r.spec.2.short
    change Pass.beginAt c≤(1+13*0+2*0)*Sweep.limit (c.x+c.y+0)
    simp only [Nat.add_zero,Nat.mul_zero,Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_lt l) r.limit.capacity
  | succ n ih =>
    let s := observer p c n
    let t := date p c n
    let i := p s.state.pc
    let d := distance s t i
    have e : (observer p c (n+1)).west=s.west+d :=
      (dispatch.bounds (invariant p c n) i).1
    have a := (dispatch.cost (invariant p c n) i).2
    have g := Nat.add_le_add ih a
    rw [←Nat.add_mul] at g
    rw [e,show 1+13*(n+1)+2*(s.west+d)=1+13*n+2*s.west+(13+2*d) by omega]
    exact Nat.le_trans g (Nat.mul_le_mul_left _ (Sweep.limit.mono (by omega)))

theorem extent (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let m := Sweep.limit (c.x+c.y+n)
    date p c n≤(1+13*n+1024*m)*m := by
  have d := limit.depth (invariant p c n)
  exact Nat.le_trans (charged p c n) (Nat.mul_le_mul_right _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
