import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestEncode

/-!
Either one or two persistent outputs, selected by a fixed instruction
suffix. The primary datum can be the result of an arbitrary prefix.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Packet (Has)
set_option maxRecDepth 5900
set_option maxHeartbeats 2900000

structure Fan (x : Row) (t : Nat) (a b : Bool) : Prop where
  main : Released x t b
  data : inlet x t=(b && a)

variable {x : Row} {t n : Nat} {w : Script} {a b : Bool}

theorem Fan.both (h : Fan x t a b) (k : Nat) :
    ray x (t+(12+4*k)) 15=b ∧ ray x (t+(12+4*k)) 22=(b && a) := by
  refine ⟨?_,?_⟩
  · rw [show 12+4*k=4*(3+k) by omega]
    exact h.main.held.hold _
  rw [h.main.channel,h.data]
  cases b <;> rfl

theorem Fan.wake (h : Fan x t a b) (k : Nat) :
    Has (ray x (t+(12+4*k))) 15 8 (cap b (b && a)) := by
  have e := h.main.window k
  rw [h.data,show (b && (b && a))=(b && a) by cases b<;>rfl] at e
  exact e

theorem air (h : Gates.Ready (ray x t) (route a) t (Gates.acc b)) (s : 4∣t) :
    Fan x (t+15) a b := by
  let q := pack (ray x t)
  obtain ⟨u,g⟩ := enlarge h
  rw [←List.append_nil (route a)] at u
  have z := u.execute
  rw [width,←Carrier.add] at z
  have d : Has (ray x (t+15)) 1 (14+8) (packet a q) := z.data
  have e := z.left
  rw [Commands.program] at e
  obtain ⟨c,p,l⟩ := status a ⟨q,bound _⟩
  dsimp only at c p l
  rw [c] at d
  obtain ⟨front,v⟩ := d.split
  have m : Released x (t+15) b := by
    refine ⟨by omega,?_,?_⟩
    · intro j hj
      by_cases k : j≤0
      · exact e _ k
      have f : ∀i:Fin 14,(0x5b2:Nat).testBit i.val=ray Carrier.background 3 (1+↑i.val) :=
        by decide +kernel
      have r := f ⟨(j-1).toNat,by omega⟩
      dsimp only at r
      rw [front _ (by omega),show (1:Int)+↑(j-1).toNat=j by omega] at r
      rw [reduce,show (Gates.phase (t+15)).val=3 by change (t+15)%4=3;omega]
      exact r
    · exact (v 0 (by decide)).symm.trans (p.trans g)
  refine ⟨m,?_⟩
  have f := m.propagate (s:=0) (by decide) v 8 7 (by decide)
  exact f.symm.trans (l.trans (congrArg (· && a) g))

def program (w : Script) (a : Bool) := Gates.script w ++ route a
def endAt (n : Nat) (w : Script) := n+16*w.length+15
def Piped (x : Row) (n : Nat) (w : Script) (a b : Bool) :=
  Gates.Ready (ray x n) (program w a) n (Gates.acc b)

theorem Piped.fan (h : Piped x n w a b) (s : 4∣n) :
    Fan x (endAt n w) a (Gates.result w b) := by
  rw [Piped,program] at h
  have r := h.run
  rw [Gates.compute,Gates.length,←Carrier.add] at r
  exact air r (by omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
