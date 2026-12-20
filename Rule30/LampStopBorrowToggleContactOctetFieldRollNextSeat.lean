import Rule30.LampStopBorrowToggleContactOctetFieldRollNextFeed

/-!
Which 24 adjacent sites have to occur just before handoff?
Compute their forward image and use preservation of rightmost
differences. The answer depends on the initial register bit and
the public gate, never on any future instruction or its value.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 12500000
set_option maxRecDepth 20000

open Rule30.LampStop.Borrow

def cap (c s : Bool) : Nat :=
  if c then (if s then 0x40ad3 else 0x189d31) else (if s then 0xb3a36c else 0xa8b20a)
def span (c s : Bool) := Plan.Packed.join 1 24 (cap c s) (top c)
def Header (v : Row) (s : Bool) := HiddenTile.Strip v (-23) 24 (Toggle.initial s).bits

private theorem check : ∀c s : Bool,∀i : Fin 24,
    (Packet.evolve (span c s) 81).testBit i.val=(Toggle.initial s).bits.testBit i.val := by
  decide +kernel

private def amend (x : Row) (c s : Bool) : Row := fun i =>
  if -24≤i ∧ i<0 then (cap c s).testBit (i+24).toNat else x i

variable {x v : Row} {c s : Bool}
private theorem staged (h : Has x 0 224 (top c)) (s : Bool) :
    Has (amend x c s) (-24) 248 (span c s) := by
  apply Has.append (n:=24) (m:=224)
  · intro i l
    rw [amend,if_pos (by omega),show (-24+↑i+24:Int).toNat=i by omega]
  intro i l
  rw [amend,if_neg (by omega),show (-24:Int)+↑(24:Nat)=0 by decide]
  exact h i l

theorem seated (h : Has x 0 224 (top c)) (e : Toggle.Fits (shift (Rule30.run x 81) 80) v)
    (a : Header v s) : Has x (-24) 248 (span c s) := by
  have g := staged h s
  suffices amend x c s=x by rwa [this] at g
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,d⟩ := exists_rightmost (r:=0) bad (fun i l=>by rw [amend,if_neg (by omega)])
  have q : -24≤j ∧ j<0 := by
    apply Classical.byContradiction
    intro f
    apply d.1
    rw [amend,if_neg f]
  apply (Ruler.front d 81).1
  let i := (j+24).toNat
  have l : i<24 := by unfold i;omega
  have b := Dial.advance (b:=24) g 81 (by omega)
  have z := b i l
  have u : (Packet.evolve (span c s) 81).testBit i=(Toggle.initial s).bits.testBit i :=
    check c s ⟨i,l⟩
  rw [show (-24:Int)+↑i=j by unfold i;omega,u] at z
  rw [←z,←a _ l,←e _ (by omega),shift,frame,
    show (-23:Int)+↑i+80=j+↑(81:Nat) by unfold i;omega]

theorem bridge (c : Bool) (k : Nat) (a : Header v s) :
    Has (Rule30.run (route c k v c c) (date c k)) (-24) 248 (span c s) := by
  have p := transferred c k v
  rw [run_add] at p
  exact seated (launch (ready c k v) c k) p a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
