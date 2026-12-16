import Rule30.CompassQueueFlareDriftCrossLastSingleton
import Rule30.CompassQueueFlareDriftSwitchSend

/-! The first station holds the common high exactly until the last decision. The four physical rows come from the independent XOR pins alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Scan.Switch (arrive testAt)
open Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)

def signal (k : Nat) (a b : Bool) := run (board k a b) (arrive k)

theorem incoming (e : a≠b) (k : Nat) : Cut.PulseAt (signal k a b) 9 false := by
  have u := (Mill.Socket.ready k).opened.send
    (z:=true) (a:=a) (b:=b) (c:=false) (by cases a <;> cases b <;> first | contradiction | decide)
  rw [Mill.Socket.change,if_neg (by decide),←run_add] at u
  have f := u.flight (22*k)
  rw [←run_add,show 15+18+26*(22*k)=arrive k by unfold arrive;omega,
    show Mill.base k-13*↑(22*k:Nat)=9 by unfold Mill.base;omega,
    decide_eq_false (by omega : (22*k)%2≠1),Bool.false_xor] at f
  exact f

theorem standby (l : 0<k) (a : Bool) (j : Nat) :
    Mill.Socket.Ready (run (board k a a) (arrive j)) 0 := by
  have u := (Mill.Socket.ready k).next (z:=true) (a:=a) (b:=a) (c:=false)
    (by cases a <;> decide) l (1+52*j)
  rw [Mill.Socket.branch,Mill.Socket.change,if_neg (by decide),←run_add,
    show 15+(7+11*(1+52*j))=arrive j by unfold arrive;omega] at u
  exact u

theorem contactOf (h : Mill.Socket.Ready x 0) : Contact x true := by
  have f : ∀i<52,x i=bare i := fun i l => by simpa [run,bare] using h 0 i l
  constructor
  · intro i l
    rw [f _ (by omega)];exact Scan.Switch.waiting.1 _ l
  have e : Packet.Has x 9 4 (word bare 9 4) := by
    intro i u
    rw [Center.word_bit _ _ u,f _ (by omega)]
  rw [Cut.packedWord e];decide +kernel

theorem read (l : 0<k) (a b : Bool) :
    run (board k a b) (testAt k) 10=highBit a b := by
  rw [Scan.Switch.separation,run_add]
  by_cases e : a=b
  · subst b
    have h := Cut.read (contactOf (standby l a k)) false
    rw [highBit,Bool.xor_self];exact h
  have h := Cut.read (Cut.contact (incoming e k)) false
  rw [show highBit a b=false by cases a <;> cases b <;> first | contradiction | decide]
  exact h

theorem previous (l : j<k) (a b : Bool) : run (board k a b) (testAt j) 10=true := by
  by_cases e : a=b
  · subst b
    rw [Scan.Switch.separation,run_add]
    exact Cut.read (contactOf (standby (by omega) a j)) false
  have u := (Mill.Socket.ready k).opened.send
    (z:=true) (a:=a) (b:=b) (c:=false) (by cases a <;> cases b <;> first | contradiction | decide)
  rw [Mill.Socket.change,if_neg (by decide),←run_add] at u
  have f := u.flight (22*j)
  rw [←run_add,show 15+18+26*(22*j)=arrive j by unfold arrive;omega] at f
  rw [Scan.Switch.separation,run_add]
  have z := Cut.baseRun f.1 2 10 (by unfold Mill.base;omega)
  exact z.trans ((same (j:=48+39*2) (by unfold Mill.base;omega)).trans (by decide))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
