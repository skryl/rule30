import Rule30.TrackBeaconLineCode

/-! Each physical decision is one ordinary bit at its own
data-dependent date. The pulse then continues into the delay line. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Pace
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
set_option Elab.async false

def wire (k : Nat) (w : Bits) := path w++Balance.blanks (reserve w.length k)

theorem ready (k : Nat) (w : Bits) :
    Installed (board k w) (launch w.length k) (wire k w) := by
  have h := installed k w
  have z : pieces k w=wire k w++[Piece.middle] := by
    rw [pieces,wire,Balance.blanks,Balance.blanks,List.replicate_succ',List.append_assoc]
  rw [z] at h
  constructor
  · apply Balance.cold
    intro i a
    have e := Balance.strip h.1 i a
    rw [board,if_neg (by
      rw [wire,width_append,Pace.length,(Balance.plain _).1]
      unfold launch edge;omega)]
    exact e
  intro i a
  rw [board,if_neg (by unfold launch edge;omega)]
  exact h.2 i a

variable (k : Nat) (u v : Bits)

theorem field (d : Bool) :
    let w:=u++d::v
    Hot (frame (board k w) (68+ticks (path u))) (launch w.length k-↑(width (path u)))
      (packet d++(path v++Balance.blanks (reserve w.length k))) := by
  have h := ready k (u++d::v)
  rw [wire,Ledger.parts,path,List.append_assoc,List.append_assoc] at h
  exact h.travel

theorem tap (d : Bool) :
    let w:=u++d::v
    run (board k w) (Ledger.time u) (Ledger.site (launch w.length k) u)=d := by
  have h := Ledger.tap (field k u v d)
  rw [←Ruler.add,Pace.duration,Pace.length,frame] at h
  simpa only [Ledger.site,Ledger.time,
    show 68+(714*u.length+17*u.count true)+615=683+714*u.length+17*u.count true by omega,
    show (↑(828*u.length:Nat):Int)=828*↑u.length by omega] using h

theorem high :
    let w:=u++true::v
    Ledger.At (run (board k w) (Ledger.time u)) (Ledger.site (launch w.length k) u-21)
      (Piece.long::(path v++Balance.blanks (reserve w.length k))) := by
  have h := Ledger.highTap (field k u v true)
  rw [←Ruler.add,Pace.duration,Pace.length,
    show 68+(714*u.length+17*u.count true)+615=Ledger.time u by unfold Ledger.time;omega] at h
  have a := Ledger.physical h
  rw [show ∀j : Int,j-↑(828*u.length:Nat)-726+↑(Ledger.time u)=Ledger.site j u-21 by
    intro j;unfold Ledger.site;omega] at a
  exact a

end Rule30.TrackBeacon.Line
