import Rule30.DoubleRelayKillPinMixed

/-!
A physical intervention at any stage up to its output can be
tested against an alternative valid suffix. This includes every
tick between the intervention and the following stationary report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Job
set_option Elab.async false

def adjustRow (x : Row) (i a : Nat) (z : Row) (t : Nat) :=
  if t<7807*i+a then run x t else run z (t-(7807*i+a))

def Join (p : Program) (s : Nat → State) (i a : Nat) (z : Row) :=
  Packet (run z (884-a)) (tape p (i+1)) (s (i+1))

variable {p : Program} {s v : Nat → State} {i a : Nat} {z : Row}

theorem Join.later (g : Join p s i a z) (e : Path p s) (l : a≤884) (n : Nat) :
    Ready p (i+1+n) (run z (7807*(n+1)-a)) (s (i+1+n)) := by
  have u : Ready p (i+1) (run z (7807-a)) (s (i+1)) := by
    have t := Packet.returned g
    rwa [←run_add,show 884-a+6923=7807-a by omega] at t
  have r := e.later u n
  rwa [←run_add,show 7807-a+7807*n=7807*(n+1)-a by omega] at r

theorem Join.packet (g : Join p s i a z) (e : Path p s) (l : a≤884) (n : Nat) :
    Packet (run z (7807*n+884-a)) (tape p (i+n+1)) (s (i+n+1)) := by
  cases n with
  | zero => exact g
  | succ n =>
    have t := (g.later e l n).written
    rwa [e,←run_add,show i+1+n=i+(n+1) by omega,
      show 7807*(n+1)-a+884=7807*(n+1)+884-a by omega] at t

theorem Join.report (g : Join p s i a z) (e : Path p s) (l : a≤884) (n : Nat) :
    Flash.Seen 27 (run z (7807*n+1339-a)) (s (i+n+1)) := by
  have f := (g.packet e l n).flash
  rwa [←run_add,show 7807*n+884-a+455=7807*n+1339-a by omega] at f

theorem Join.after (g : Join p s i a z) (e : Path p s) (l : a≤884)
    (q : State) (t : Nat) (u : 7807*i+a≤t) :
    (Flash.alarm 27 q).fires (run z (t-(7807*i+a))) ↔
      ∃ n,t=7807*n+1339 ∧ s (n+1)=q := by
  constructor
  · intro f
    obtain ⟨n,h,k⟩ := Flash.nearby (k:=27) (by decide) (t-7807*i)
    change 7807*n+1339≤_ at h
    change _≤7807*n+1339+4379 at k
    have w := (g.report e l n).window (u:=t-(7807*i+a)) (r:=q) (by omega) (by omega)
    have j := w.mp f
    exact ⟨i+n,by omega,j.2⟩
  rintro ⟨n,rfl,m⟩
  have f := g.report e l (n-i)
  rw [show i+(n-i)=n by omega,show 7807*(n-i)+1339-a=7807*n+1339-(7807*i+a) by omega] at f
  exact f.read.mpr m

theorem Join.all (g : Join p s i a z) (e : Path p s) (h : Path p v) (l : a≤884)
    (q : State) (t : Nat) :
    (Flash.alarm 27 q).fires (adjustRow (input p (v 0)) i a z t) ↔
      ∃ n,t=7807*n+1339 ∧ (if n<i then v (n+1) else s (n+1))=q := by
  rw [adjustRow]
  split
  · rename_i u
    rw [h.detect]
    apply exists_congr
    intro n
    apply and_congr_right
    intro eq
    rw [if_pos (by omega)]
  rename_i u
  rw [g.after e l _ _ (by omega)]
  apply exists_congr
  intro n
  apply and_congr_right
  intro eq
  rw [if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Job
