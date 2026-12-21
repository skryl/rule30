import Rule30.LampStopCarrier29RimQuarterDuetChecks

/-! A single update of any of the three actual registers at a checkpoint drives the unmodified suffix. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

variable {x y : Row} {n t p : Nat} {b e : Bool} {s : State} {u v : List Op}

def Keep (y x : Row) (n : Nat) := ∀i> -↑(n+8:Nat), y i=x i

private theorem low (s : State) (p i : Nat) (l : i<8) :
    (word p s).testBit i=(p%256).testBit i := by
  have z : word p s % 2^8=p%256 := by unfold word;omega
  have f := Nat.testBit_mod_two_pow (word p s) 8 i
  rw [z,decide_eq_true l,Bool.true_and] at f
  exact f.symm

theorem At.renew (a : At x n p s) (k : Keep y x n) :
    At y n p (read y n) := by
  intro i l
  by_cases g : i<8
  · rw [k _ (by omega),a i l,low _ _ _ g,low _ _ _ g]
  have d := bits_word (read y n) p
  have r := congrArg (fun q : State => q.pair.val) d
  change ((word p (read y n)).testBit 9).toNat+2*((word p (read y n)).testBit 10).toNat=
    (y (-↑(n+9:Nat):Int)).toNat+2*(y (-↑(n+10:Nat):Int)).toNat at r
  have c := (show ∀u v w z : Bool,
      u.toNat+2*v.toNat=w.toNat+2*z.toNat → u=w ∧ v=z by decide)
    ((word p (read y n)).testBit 9) ((word p (read y n)).testBit 10)
    (y (-↑(n+9:Nat):Int)) (y (-↑(n+10:Nat):Int)) r
  rcases (by omega : i=8 ∨ i=9 ∨ i=10) with rfl|rfl|rfl
  · exact (congrArg State.high d).symm
  · exact c.1.symm
  exact c.2.symm

theorem Keep.shows {v : Trace} (k : Keep y x n) (h : Shows x n v) :
    Shows y n v := by
  intro i l
  rw [←h i l,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same (a:=1-↑n) (fun j hj => k j (by omega)) i (1-↑n) (by omega),
    Ruler.same (a:=1-↑n) (fun j hj => k j (by omega)) i (2-↑n) (by omega)]

theorem Ready.reuse (a : Ready x n b e t s) (k : Keep y x n) :
    Ready y n b e t (read y n) := ⟨a.data.renew k,k.shows a.source⟩

theorem Ready.resume {w : List Op} (a : Ready x n b e t s)
    (c : valid b e t (u++(v++w))=true) (k : Keep y (frame x (ticks 0 u)) n) :
    read (frame y (ticks 0 v)) n=execute (read y n) v :=
  ((a.play (split c).1).reuse k).prefix (split c).2

def switch (s : State) : State := ⟨!s.high,s.pair⟩

theorem invert (x : Row) (n : Nat) : Keep (Register.flip x n) x n := by
  intro i g
  rw [Register.flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]

theorem inversion (x : Row) (n : Nat) :
    read (Register.flip x n) n=switch (read x n) := by
  simp only [read,switch,Register.flip,Quad.Pulse.Beat.Toggle.Meet.force,
    if_true,if_neg (show (-↑(n+9:Nat):Int) ≠ -↑(n+8:Nat) by omega),
    if_neg (show (-↑(n+10:Nat):Int) ≠ -↑(n+8:Nat) by omega)]

theorem Ready.switch (a : Ready x n b e t s) :
    Ready (Register.flip x n) n b e t (Duet.switch s) := by
  have q := a.reuse (invert _ _)
  rwa [inversion,a.bits] at q

theorem Ready.changed (a : Ready x n b e t s) (c : valid b e t v=true) :
    read (frame (Register.flip x n) (ticks 0 v)) n=execute (Duet.switch s) v :=
  (a.switch.play c).bits

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
