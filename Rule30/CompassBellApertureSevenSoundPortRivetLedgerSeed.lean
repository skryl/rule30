import Rule30.CompassBellApertureSevenSoundPortRivetLedgerPanel
import Rule30.HiddenTilePacket

/-! One fixed word per input symbol. The lower row depends only on
length, threshold and separation. The eastern end is the same
launch and then zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

def seed (n k : Nat) (w : Data) : Row := fun i=>
  let s:=origin n w.length k
  let l:=launch n w.length k
  if i<s then base n w.length k i else
  if i<l then (HiddenTile.Balance.image 0 (Pace.path w)).testBit (i-s).toNat else
  if i<l+234 then (HiddenTile.initial false).testBit (i-l).toNat else false

def block (d : Bool) := HiddenTile.Balance.image 0 (Pace.packet d)
def beginAt (n m k i : Nat) := launch n m k-828*↑i

variable {n k : Nat} {u v w : Data} {d : Bool}

theorem installed (n k : Nat) (w : Data) :
    Installed (seed n k w) (launch n w.length k) (Pace.path w) := by
  constructor
  · apply HiddenTile.Balance.cold
    intro i l
    rw [Pace.length] at l ⊢
    rw [show launch n w.length k-↑(828*w.length:Nat)+↑i=origin n w.length k+↑i by
      unfold launch;omega]
    simp only [seed,launch,if_neg (show ¬origin n w.length k+↑i<origin n w.length k by omega),
      if_pos (show origin n w.length k+↑i<origin n w.length k+828*↑w.length by omega),
      show (origin n w.length k+↑i-origin n w.length k).toNat=i by omega]
  intro i l
  simp only [seed,if_neg (show ¬launch n w.length k+↑i<origin n w.length k by unfold launch;omega),
    if_neg (show ¬launch n w.length k+↑i<launch n w.length k by omega),
    if_pos (show launch n w.length k+↑i<launch n w.length k+234 by omega),
    show (launch n w.length k+↑i-launch n w.length k).toNat=i by omega]

theorem shared (n k : Nat) (w : Data) :
    Below (seed n k w) (base n w.length k) (origin n w.length k) :=
  fun _ l=>if_pos l

theorem east (n k : Nat) (w : Data) (i : Int) (l : launch n w.length k+234≤i) :
    seed n k w i=false := by
  rw [seed]
  rw [if_neg (by unfold launch at l;omega),if_neg (by omega),if_neg (by omega)]

theorem remainder (n k : Nat) (u v : Data) :
    Cold (seed n k (u++v)) (beginAt n (u++v).length k u.length) 0 (Pace.path v) := by
  have h := (installed n k (u++v)).1
  rw [parts] at h
  have a := h.endOf
  rw [Pace.length,show launch n (u++v).length k-↑(828*u.length:Nat)=
    beginAt n (u++v).length k u.length by unfold beginAt;omega] at a
  exact a.phase_eq (by have := phase u;omega)

theorem literal (n k : Nat) (u v : Data) (d : Bool) :
    Strip (seed n k (u++d::v)) (beginAt n (u++d::v).length k (u.length+1)) 828 (block d) := by
  have a := remainder n k u (d::v)
  rw [Pace.path] at a
  have b := HiddenTile.Balance.strip a
  rw [(Pace.sizes d).1,show beginAt n (u++d::v).length k u.length-↑(828:Nat)=
    beginAt n (u++d::v).length k (u.length+1) by unfold beginAt;omega] at b
  exact b

theorem symbol (n k : Nat) (u v : Data) (d : Bool) :
    let j:=launch n (u++d::v).length k
    run (seed n k (u++d::v)) (time u) (site j u)=d :=
  sample (installed ..)

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
