import Rule30.BobbinLogicReturnRaceSlot

/-! A left or right signal writes one binary digit of its choice.
Whichever side writes, the source advances both input streams.
The other stream is still available on the same orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Merge
open Drift (Sends Wait flat)
open Action (act below)
open Reel (ticks)
set_option Elab.async false

def bank (u : Tape) (x : Nat) (v : Tape) : State := ⟨4,u++ticks 1 x++v⟩

def left (a : Bool) (u : Tape) := fire (u++ticks 1 a.toNat)
def right (a : Bool) (v : Tape) := fire (ticks 1 a.toNat++v)

variable {u v w z : Tape}

theorem still (x : Nat) (l : Wait 29 u w) (r : Wait 29 v z) :
    turns (bank u x v) 29=bank w x z := by
  have a := (l.join (retain x)).join r
  have h := Scale.closes (p:=4) (q:=4) (a:=u++ticks 1 x++v) (i:=flat 29)
    (by rw [a.1];rfl)
  rw [a.2] at h
  exact h

theorem complete (h : Sends arrival u emission v) : turns ⟨4,u⟩ 29=⟨4,v⟩ := by
  have j := Scale.closes (p:=4) (q:=4) (a:=u) (i:=arrival) (by rw [h.1,close])
  rw [h.2] at j
  exact j

theorem writeLeft (x : Nat) (u : Tape) (a : Bool) (r : Sends emission v emission z) :
    turns (bank (left a u) x v) 29=bank u (2*x+a.toNat) z := by
  have h := ((active (u++ticks 1 a.toNat)).join (charge true x)).join r
  rw [List.append_assoc u,←Reel.ticks_add,Nat.add_comm a.toNat] at h
  exact complete h

theorem writeRight (x : Nat) (v : Tape) (a : Bool) (l : Sends arrival u arrival w) :
    turns (bank u x (right a v)) 29=bank w (2*x+a.toNat) v := by
  have h := (l.join (charge false x)).join (active (ticks 1 a.toNat++v))
  rw [←List.append_assoc _ _ v,List.append_assoc w,←Reel.ticks_add] at h
  exact complete h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Merge
