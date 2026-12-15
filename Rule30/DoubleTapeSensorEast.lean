import Rule30.DoubleTapeSensorAlarm

/-! Nine cells at the end of the last geometric return are
forced. Thus the remaining observable prefix starts nine sites
past the incoming command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Receiver.Socket (Transfer.Ready)
open Receiver.Socket.Transfer (reset value)
set_option Elab.async false

def portWord (q : Bool) := if q then 259 else 238
private def packetWord (q : Bool) :=
  (3210 ||| ((3:Nat) <<< 16)) ||| (Direction.gateWord false true false q <<< 18)

private theorem output (q : Bool) : 9≤Quick.clear (packetWord q) 38 20 ∧
    ∀ i : Fin 9, (evolve (packetWord q) 20).testBit i.val=(portWord q).testBit i.val := by
  decide +revert +kernel

variable {x y : Row}

private theorem first (a : Rearm.Loaded x (Rearm.loop 0 0)) :
    Fits (frame (Rearm.inlet x 0) 5910) 166 18 (3210 ||| (3 <<< 16)) := by
  have e (i : Int) (hi : i<184) : frame (Rearm.inlet x 0) 5910 i=
      frame (Rearm.twin x 0 0) 5910 i := by
    rw [show 5910=5909+1 by decide,Ruler.add,Ruler.add]
    apply light_cone
    exact fun j _ _ => a.1.twinStart _ _ (by decide) j (by omega)
  have h := a.live
  have pair := reset h.1
  have v : value (Rearm.twin x 0 0)=3 := h.2.digit
  have low : Rearm.twin x 0 0 182=true ∧ Rearm.twin x 0 0 183=true := by
    unfold value Direction.rawPair at v
    cases i : Rearm.twin x 0 0 182 <;> cases j : Rearm.twin x 0 0 183 <;>
      simp [i,j] at v ⊢
  have tail : Fits (frame (Rearm.twin x 0 0) 5910) 182 2 3 := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact pair.1.trans low.1
    exact pair.2.trans low.2
  have start := h.2.ready h.1
  have b := Fits.join start tail (by decide)
  intro i hi
  rw [e _ (by omega)]
  exact b i hi

private theorem emerge (a : Rearm.Loaded x (Rearm.loop 0 0)) :
    Fits (frame x 5973) 166 9 (portWord (!x (Rearm.pin 0))) := by
  have p : Fits (frame (Rearm.inlet x 0) 5910) 166 38 (packetWord (!x (Rearm.pin 0))) :=
    (first a).join a.1.enter (by decide)
  obtain ⟨l,f⟩ := output (!x (Rearm.pin 0))
  intro i hi
  have e := (Quick.reveal p 20 i (by omega)).trans (f ⟨i,hi⟩)
  rw [Rearm.inlet,←Ruler.add,←Ruler.add] at e
  exact e

theorem eastOutput (a : LeftEq x (Ring.east.make y)) (g : x 1=true) :
    Fits (Guarded.after x 5973 5420) 0 9 (portWord (!x 0)) := by
  have b := emerge (Rearm.tile.load (d:=Rearm.loop 0 0) a g)
  rw [Rearm.align,move,shift,show (Rearm.pin 0)+ -Rearm.pin (Rearm.loop 0 0).count=0 by
    rw [show (Rearm.loop 0 0).count=0 by rfl];omega] at b
  intro i hi
  have e := b i hi
  rw [shift] at e
  rw [Guarded.after,shift,show (0:Int)+i+ -↑(5420:Nat)=166+i+ -Rearm.pin (Rearm.loop 0 0).count by
    rw [show Rearm.pin (Rearm.loop 0 0).count=5586 by decide];omega]
  exact e

theorem Ready.port (h : Sensor.Ready x) : Fits (probe x) 0 9 (portWord (x 0)) := by
  have a := h.route 13 (by decide)
  have b : LeftEq (seek x 13) (Ring.east.make (gate material)) := a.1
  have e := eastOutput b a.2
  rw [seek,Guarded.after_after,show elapsed 13+5973=91617 by decide,
    show width 13+5420=91595 by decide,probe.beginTime] at e
  have z : Guarded.after (seek x 13) 5973 5420 0=(!seek x 13 0) :=
    (Ring.east.send b a.2).2.2.1.trans (Ring.east.act _)
  rw [seek,Guarded.after_after,show elapsed 13+5973=91617 by decide,
    show width 13+5420=91595 by decide,probe.beginTime,h.opening.2.2.1] at z
  rw [←z] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
