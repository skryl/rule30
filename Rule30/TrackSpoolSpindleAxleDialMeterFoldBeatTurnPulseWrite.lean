import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulse

/-!
A counter write consumes all five sites at a poll. Both new bits
are available within two ordinary Rule 30 ticks. No later timing
assumption is needed for the write, including on the final visit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has evolve)
open HiddenTile.Relay (put)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4400

def read (z : Row) (j : Int) := (z (j+2)).toNat+2*(z j).toNat
def written (z : Row) (j : Int) :=
  (Rule30.run z 1 (j+3)).toNat+2*(Rule30.run z 2 (j+2)).toNat
def amount (s : State) := if s.en then (if s.dir then 1 else 3) else 0
def switch (z : Row) (j : Int) (p : Bool) := put z (j+4) p

theorem count (s : State) :
    s.write.value=(s.value+amount s)%4 ∧ s.write.en=s.en ∧
    (s.en=true → s.write.dir=s.dir) := by
  rcases s with ⟨p,b,d,a⟩
  revert p b d a
  decide +kernel

theorem logic (s : State) :
    s.bits.testBit 0=s.hi ∧ s.bits.testBit 1=s.dir ∧ s.bits.testBit 2=s.lo ∧
    s.bits.testBit 3=false ∧ s.bits.testBit 4=s.en ∧
    (evolve s.bits 1).testBit 2=s.write.lo ∧ (evolve s.bits 2).testBit 0=s.write.hi := by
  rcases s with ⟨p,b,d,a⟩
  revert p b d a
  decide +kernel

variable {s : State} {z : Row} {j : Int}

theorem sites (h : Has z j 5 s.bits) :
    z j=s.hi ∧ z (j+1)=s.dir ∧ z (j+2)=s.lo ∧ z (j+3)=false ∧ z (j+4)=s.en ∧
    Rule30.run z 1 (j+3)=s.write.lo ∧ Rule30.run z 2 (j+2)=s.write.hi := by
  obtain ⟨a,b,c,d,e,f,g⟩ := logic s
  have r := Dial.advance (b:=3) h 1 (by decide) 2 (by decide)
  have t := Dial.advance (b:=1) h 2 (by decide) 0 (by decide)
  have u := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [frame,show j+↑(2:Nat)+↑(1:Nat)=j+3 by omega] at r
  rw [frame,show j+↑(0:Nat)+↑(2:Nat)=j+2 by omega] at t
  exact ⟨u.symm.trans a,(h 1 (by decide)).symm.trans b,(h 2 (by decide)).symm.trans c,
    (h 3 (by decide)).symm.trans d,(h 4 (by decide)).symm.trans e,r.symm.trans f,t.symm.trans g⟩

theorem operation (h : Has z j 5 s.bits) :
    read z j=s.value ∧ written z j=(s.value+amount s)%4 := by
  obtain ⟨a,_,b,_,_,c,d⟩ := sites h
  rw [read,written,a,b,c,d,←(count s).1]
  exact ⟨rfl,rfl⟩

theorem useEnable (h : Has z j 5 s.bits) (p : Bool) :
    Has (switch z j p) j 5 {s with en:=p}.bits := by
  intro i r
  have g : ∀b u v w : Bool, ∀i : Fin 5,
      (State.mk p u v w).bits.testBit i.val =
        if i.val=4 then p else (State.mk b u v w).bits.testBit i.val := by
    revert p
    decide +kernel
  have q := g s.en s.lo s.dir s.hi ⟨i,r⟩
  change ({s with en:=p} : State).bits.testBit i=if i=4 then p else s.bits.testBit i at q
  rw [q,h _ r,switch,put]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem branch (h : Has z j 5 s.bits) :
    written (switch z j true) j≠written (switch z j false) j := by
  rw [(operation (useEnable h true)).2,(operation (useEnable h false)).2]
  rcases s with ⟨p,b,d,a⟩
  cases p <;> cases b <;> cases d <;> cases a <;> decide

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
