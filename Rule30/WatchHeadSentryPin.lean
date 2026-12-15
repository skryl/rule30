import Rule30.WatchHeadSentryGate

/-! After thirteen ticks the result occupies site 29. All sites to its left have a common state for both outcomes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

theorem baseline {y : Nat} (h : valid y) (t : Nat) (f : t<20) :
    ¬Watched.alarm.fires (run (installed y) t) := by
  obtain ⟨a,b⟩ := stage h _ f
  rw [b,Watched.alarm_iff,Watched.Control.center,Watched.Control.edge]
  exact fun e => Bool.false_ne_true (((close f a).1 e.1).symm.trans e.2)

theorem channel {y : Nat} (h : valid y) :
    word y 13%2^28=34243558 ∧ (word y 13).testBit 28=active y := by
  have a := (stage h 13 (by decide)).1
  rw [accepts,if_neg (by decide)] at a
  refine ⟨a.1.trans (by cases active y <;> rfl),?_⟩
  have p : ∀ b : Bool,∀ u∈(table b 13).2, u.testBit 0=b := by decide +kernel
  have e := p (active y) _ (List.contains_iff_mem.mp a.2)
  have k := Watched.initial (word y 13/2^28) 8 0 (by decide)
  rw [←k,←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight] at e
  exact e

theorem pin {y : Nat} (h : valid y) : run (installed y) 13 29=active y := by
  rw [(stage h _ (by decide)).2,show (29:Int)=1+↑(28:Nat) by decide,Watched.Control.right]
  exact (channel h).2

theorem shared {y z : Nat} (h : valid y) (a : valid z) (i : Int) (l : i<29) :
    run (installed y) 13 i=run (installed z) 13 i := by
  rw [(stage h _ (by decide)).2,(stage a _ (by decide)).2,build,build]
  split
  · rfl
  rw [Watched.initial _ 28 _ (by omega),(channel h).1,
    ←(channel a).1,←Watched.initial _ 28 _ (by omega)]

theorem contact {y : Nat} (h : valid y) (q : Bool) :
    (alarm q).fires (run (installed y) (delay q)) ↔ run (installed y) 13 29=true := by
  rw [detects h q _ (due q),pin h]
  simp

def accept (n : Nat) (ok : Nat → Bool) : Nat → Bool :=
  match n with
  | 0 => ok
  | i+1 => fun y => !active y && accept i ok (cycle y)

def Silence (q : Bool) (x : Row) (n : Nat) :=
  quiet x n ∧ ∀ t<n, ¬(alarm q).fires (run x t)

theorem through {y : Nat} (h : valid y) {n : Nat} {ok : Nat → Bool}
    (e : accept n ok y=true) (q : Bool) :
    ∃ z, valid z ∧ ok z=true ∧ run (installed y) (20*n)=installed z ∧
      Silence q (installed y) (20*n) := by
  induction n generalizing y with
  | zero => exact ⟨y,h,e,rfl,fun _ a => by omega,fun _ a => by omega⟩
  | succ n ih =>
    rw [accept,Bool.and_eq_true,Bool.not_eq_true'] at e
    obtain ⟨a,b⟩ := runCycle h e.1
    obtain ⟨z,v,k,r,s,d⟩ := ih a e.2
    rw [Nat.mul_succ,Nat.add_comm]
    refine ⟨z,v,k,by rw [run_add,b,r],?_,?_⟩
    · intro t l
      by_cases g : t<20
      · exact baseline h _ g
      rw [show t=20+(t-20) by omega,run_add,b]
      exact s _ (by omega)
    intro t l
    by_cases g : t<20
    · exact missed h e.1 q _ g
    rw [show t=20+(t-20) by omega,run_add,b]
    exact d _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
