import Rule30.CompassQueueLampTap

/-! A physical contact certificate for a fixed-site signal. The
certificate is about the orbit. The detector itself just watches
eight consecutive values of ordinary site one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Ruler (frame)
open Quad.Glider.Courier (Below rewind rewind_low rewind_high)
open Quad.Glider.Lamp (flash seen handoffSignal)
open ReturnMemory (destination reverseAt)
open Packet (Has)
open FastReturn (alarm)

def base (m : Nat) : Int := 6*↑m-7
def cell (m : Nat) := base m+34

def wave (m : Nat) : Row := fun i =>
  reverseAt (FastReturn.rail destination m) (base m-1-i).toNat

def shield (m : Nat) :=
  rewind (fun i => guard.testBit (i-base m).toNat) (wave m) (base m) 16

def Contact (x : Row) (m : Nat) := Below x (shield m) (cell m)

variable {x : Row} {m d : Nat}

theorem Contact.pad (a : Contact x m) : Has x (base m) 34 guard := by
  intro i h
  rw [a _ (by unfold cell;omega),shield,rewind_high _ _ _ _ _ (by omega),
    show (base m+↑i-base m).toNat=i by omega]

theorem Contact.lower (a : Contact x m) : Below (frame x 16) (wave m) (base m) := by
  intro i hi
  have e : frame x 16 i=frame (shield m) 16 i :=
    light_cone (fun k _ _ => a k (by unfold cell;omega))
  rw [e]
  exact rewind_low _ _ _ _ _ hi

theorem Contact.mode (a : Contact x m) :
    ReturnMemory.Out (run x 16) (6*↑m+8) (!(x (cell m))) := by
  have e := emission (combine a.pad)
  change (ReturnMemory.outgoing (!(x (cell m)))).testBit
    (Center.Reverse.word (run x 16) (6*↑m+8+1) 13)=true
  have shift (t n : Nat) (i : Int) :
      Center.Reverse.word (frame x t) i n=Center.Reverse.word (run x t) (i+↑t) n := by
    induction n generalizing i with
    | zero => rw [Center.Reverse.word,Center.Reverse.word]
    | succ n ih =>
      rw [Center.Reverse.word,Center.Reverse.word,ih,frame]
      rw [show i+1+↑t=i+↑t+1 by omega]
  unfold ReturnMemory.Out Center.Cycle.Member at e
  rw [Int.sub_add_cancel,shift,show base m+↑(16:Nat)=6*↑m+8+1 by unfold base;omega] at e
  exact e

theorem Contact.ready (a : Contact x m) :
    FastReturn.Ready (run x 36) m (x (cell m)) := by
  have h : Motion.Left (run x 16) (6*↑m+8)
      (reverseAt (FastReturn.rail destination m)) := by
    intro i
    have g := a.lower (base m-1-↑i) (by omega)
    rw [frame,wave,show base m-1-↑i+↑(16:Nat)=6*↑m+8-↑i by unfold base;omega,
      show (base m-1-(base m-1-↑i)).toNat=i by omega] at g
    exact g
  have v := a.mode.bend h
  rw [←run_add,Int.add_sub_cancel,Bool.not_not] at v
  exact ⟨v.1,v.2⟩

structure Armed (x : Row) (d m : Nat) : Prop where
  contact : Contact (run x d) m
  room : 3*(d+36)+46≤m

def arrival (d m : Nat) := d+36+10*m

theorem Armed.landed (a : Armed x d m) :
    FastReturn.Ready (run x (d+36)) m (run x d (cell m)) := by
  rw [run_add]
  exact a.contact.ready

theorem Armed.heard (a : Armed x d m) (t : Nat) :
    flash x t ↔ arrival d m≤t ∧ (t-arrival d m)%17=1 ∧ run x d (cell m)=true :=
  handoffSignal a.landed a.room t

theorem Armed.detects (a : Armed x d m) :
    seen x ↔ run x d (cell m)=true := by
  constructor
  · rintro ⟨t,g⟩
    exact ((a.heard t).mp g).2.2
  intro v
  exact ⟨arrival d m+1,(a.heard _).mpr ⟨by omega,by omega,v⟩⟩

theorem Armed.spatial (a : Armed x d m) (t : Nat) :
    alarm.fires (run x t) ↔
      arrival d m≤t ∧ (t-arrival d m)%17=0 ∧ run x d (cell m)=true := by
  have u := a.landed
  have f := a.room
  cases m with
  | zero => omega
  | succ m => exact FastReturn.handoff u (by omega) t

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
