import Rule30.GridRevisitMajorityTrailRotorGateEdit

/-!
A single live decision controls the spacing of every later comparison on the unchanged period-500 continuation.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio

namespace Gate
variable {h b : Bool}


def stride (b : Bool) := 336+12*b.toNat

theorem stride_ok (b : Bool) (k : Nat) :
    336*k+(12*(k*b.toNat)+30)=stride b*k+30 := by
  cases b <;> simp [stride] <;> omega

theorem period (hn : 2≤n) (a : Mark x n (tripleCode q)) (d : drop x n=stock)
    (k : Nat) :
    steps x (stride (guard q)*k+30) (n+500*k+15)=guard q := by
  have p : Present x n 0 q := ⟨rfl,a⟩
  obtain ⟨c,r,v⟩ := endless hn p d k
  rw [Nat.zero_add] at c
  have t := compare c (z:=false) (s:=stock) (by
    rw [v,send,paid _ stable]
    exact expose)
  rw [←steps_add,r,stride_ok] at t
  exact t

theorem force (hn : 2≤n) (a : Mark x n (tripleCode (h,true,false)))
    (d : drop x n=stock) (b : Bool) (k : Nat) :
    steps (trial x n b) (stride b*k) (n+500*k+15)=b := by
  cases k with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,steps,trial,RingScan.replace,if_pos rfl]
  | succ k =>
    have g : drop x n=send false stock := by
      rw [d,send,paid _ stable];exact expose
    obtain ⟨u,v⟩ := route hn a g b
    have w := u.pulses.stock v stable
    have r := period (by omega) u.mark w k
    have e : guard (delivered b false)=b := by cases b <;> rfl
    rw [e,←steps_add,←steps_add] at r
    rw [Nat.mul_succ,Nat.mul_succ,show n+(500*k+500)+15=n+500+500*k+15 by omega,
      show stride b*k+stride b=306+(12*b.toNat+(stride b*k+30)) by unfold stride;omega]
    exact r

end Gate
end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
