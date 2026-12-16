import Rule30.TagRelayApexSpareCross
import Rule30.TagRelayApexGuardianFlight

/-! Run the relabelled counter with any number of both early and late interventions. At each return the row is ready for the actual next command. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Guardian (Mode)
open Bridge (compile output script)
namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

variable {t : Nat}

open Guardian (Faults)

/-- The later intervention clears an actual cell of the newly produced
instruction. It never reads the phase or the result of the earlier edit. -/
def interrupt (x : Row) (a : Mode) := Clear.erase (flight x a 541271) 175

def slice (x : Row) (a : Mode) (b : Bool) (t : Nat) :=
  if b=true ∧ 541271≤t then run (interrupt x a) (t-541271)
  else flight x a t

theorem pendingHigh (F : Table) (z : F 6=F 5) (g : Ready x ((compile F).tape y) i)
    (a : Mode) (h : F i=5) : flight x a 541271 175=true := by
  have b := Clear.sample (entry F z g a)
  rw [h,Fir.view_run,view,←tail x a (by decide)] at b
  exact b.trans (by decide +kernel)

theorem advance (F : Table) (z : F 6=F 5) (g : Ready x ((compile F).tape y) i)
    (a : Mode) (b : Bool) :
    Ready (slice x a b length) y (if b then Clear.silence (F i) else F i) := by
  have u := entry F z g a
  cases b
  · rw [slice,if_neg (by simp),if_neg (by decide)]
    have w := Lift.landed u
    have e : view (run (view (flight x a 541235) 170) 443) (-170)=flight x a length := by
      funext j
      rw [Fir.view_run,view,view,show (170:Int)+(-170+j)=j by omega,←tail x a (by decide)]
      rfl
    rwa [e,Bridge.after] at w
  rw [slice,if_pos (by decide),if_pos rfl,show length-541271=407 by decide]
  have w := Clear.landed u
  have e : Clear.erase (run (view (flight x a 541235) 170) 36) 5=
      view (interrupt x a) 170 := by
    funext j
    rw [Clear.erase,Fir.view_run,view,view,interrupt,Clear.erase,←tail x a (by decide)]
    simp only [show (170:Int)+j=175 ↔ j=5 by omega]
  have d : view (run (view (interrupt x a) 170) 407) (-170)=run (interrupt x a) 407 := by
    funext j
    rw [Fir.view_run,view,view,show (170:Int)+(-170+j)=j by omega]
  rwa [e,d,Bridge.after] at w

def board (x : Row) (a : Faults) (b : Mask) : Nat → Row
  | 0 => x
  | k+1 => slice (board x a b k) (a k) (b k) length

def trial (x : Row) (a : Faults) (b : Mask) (t : Nat) :=
  slice (board x a b (t/length)) (a (t/length)) (b (t/length)) (t%length)

theorem atTick (x : Row) (a : Faults) (b : Mask) (k : Nat) (l : t<length) :
    trial x a b (length*k+t)=slice (board x a b k) (a k) (b k) t := by
  rw [trial,show (length*k+t)/length=k by unfold length at *;omega,
    show (length*k+t)%length=t by unfold length at *;omega]

theorem interval (x : Row) (a : Faults) (b : Mask) (k : Nat) (l : t≤length) :
    trial x a b (length*k+t)=slice (board x a b k) (a k) (b k) t := by
  by_cases e : t=length
  · rw [e,←Nat.mul_succ,←Nat.add_zero (length*(k+1)),atTick x a b (k+1) (by decide)]
    have z (u : Row) (p : Mode) (q : Bool) : slice u p q 0=u := by
      simp [slice,flight,run]
    rw [z,board]
  exact atTick x a b k (by omega)

theorem clean (x : Row) (t : Nat) :
    trial x (fun _ => .pass) (fun _ => false) t=run x t := by
  have d (j : Nat) : board x (fun _ => .pass) (fun _ => false) j=run x (length*j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [board,ih,Nat.mul_succ,run_add]
      simp [slice,pass]
  rw [trial,d,slice,if_neg (by simp),pass,←run_add,Nat.div_add_mod]

def stock (f : Feed) (m : Mask) := Beacon.Long.program (command f m)
def Start (x : Row) (f : Feed) (m : Mask) (r : Active) :=
  Ready x (Stream.tape (stock f m) 0) (code f m r 0)

theorem resume (g : Start x f m r) (a : Faults) (b : Mask) (k : Nat) :
    Ready (board x a b k) (Stream.tape (stock f m) k) (code f (live m b) r k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [board]
    have w := advance (command f m k) (alias f m k)
      ⟨ih.base.trans (Stream.installed (stock f m) k),ih.word⟩ (a k) (b k)
    rwa [produces,delayed] at w

theorem active (g : Start x f m r) (a : Faults) (b : Mask) (k : Nat) :
    Ready (board x a b k) ((compile (command f m k)).tape (Stream.tape (stock f m) (k+1)))
      (code f (live m b) r k) :=
  ⟨(resume g a b k).base.trans (Stream.installed (stock f m) k),(resume g a b k).word⟩

theorem restored (g : Start x f m r) (a : Faults) (b : Mask) (k : Nat) :
    Ready (trial x a b (length*k)) (Stream.tape (stock f m) k) (code f (live m b) r k) := by
  rw [←Nat.add_zero (length*k),atTick x a b k (by decide),slice,if_neg (by omega),
    flight,if_pos (by decide),run]
  exact resume g a b k

end Repeater.Spare


end Rule30.TagRelay.Apex
