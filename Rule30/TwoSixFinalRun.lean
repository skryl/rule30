import Rule30.TwoSixFinalPins

/-!
Read the entire instruction result on one mounted Rule 30 orbit.
The stationary detector covers *every* physical time. A false
report excludes all later accidental hits, including after the sweep.
-/
namespace Rule30.Two.Six.Final
open Ruler Chain
open Cell (Job)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm (detector mount src)
open Duplex.Signed (fitted)
open Ray (Table Label)

variable {m : Nat} (z : Job m)

def deadline := Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm.time (n z)
def report := scan (watch z) (startAt z)
def record := decode (report z) m z.xs.length

theorem upper (t : Nat) (i : Int) (hi : src (n z)≤i) :
    frame (watch z) t i=frame (physical z) t i := by
  rw [installed,fitted.upper _ _ _ _ hi]

theorem raw (k : Nat) :
    report z k=run (watch z) (1+8*(k+1)) (startAt z+5-8*(k+1:Int)) := Chain.timing _ _ _

theorem reading : Shows z (report z) z.answer := by
  intro i l
  obtain ⟨h,e⟩ := ready z
  have r := h.bus.selected l
  rw [e] at r
  rw [report,scan,Chain.read,stage,← add,upper z _ _ (by rw [addr,location];omega),add]
  exact r

theorem handoff {k : Nat} (l : k≤size z) :
    run (watch z) (time k) (position (startAt z) k)=z.answer := by
  obtain ⟨h,e⟩ := ready z
  have r := h.bus.choice l
  rw [command,stage,← add,e] at r
  rw [← upper z _ _ (by rw [addr,location];omega),frame,
    show addr (startAt z) k+↑(1+8*k:Nat)=position (startAt z) k by unfold addr position;omega] at r
  exact r

theorem closing :
    let t := time (size z)
    let j := position (startAt z) (size z)
    run (watch z) t (j-6)=z.alarm false ∧ run (watch z) t (j-11)=z.alarm true := by
  have r := (ready z).1.close.raw
  unfold stage at r
  rw [← add,← upper z _ _ (by rw [addr,location];omega),
    ← upper z _ _ (by rw [addr,location];omega),frame] at r
  dsimp only
  rw [show position (startAt z) (size z)-6=addr (startAt z) (size z)-6+↑(time (size z))
    by unfold position addr time;omega,
    show position (startAt z) (size z)-11=addr (startAt z) (size z)-11+↑(time (size z))
    by unfold position addr time;omega]
  exact r

theorem result (v : Allowed z.xs) : record z=Finite.step z.p (z.q,z.xs) := by
  rw [record,(reading z).result v,← z.selected_record v,z.physical.record v z.ordinary]

theorem answer (v : Allowed z.xs) :
    z.alarm z.answer=true ↔ Finite.stopped z.p (Finite.step z.p (z.q,z.xs)) := by
  rw [← z.physical.halt]
  exact z.stop v

theorem fired (v : Allowed z.xs) :
    detector.eventually (watch z) ↔ Finite.stopped z.p (Finite.step z.p (z.q,z.xs)) := by
  obtain ⟨e,g⟩ := signal z
  rw [installed,fitted,mount.eventually g,e,answer z v]

theorem onTime (v : Allowed z.xs) :
    detector.fires (run (watch z) (deadline z)) ↔ Finite.stopped z.p (Finite.step z.p (z.q,z.xs)) := by
  obtain ⟨e,g⟩ := signal z
  rw [installed,fitted,deadline,mount.fires g,e,answer z v]

theorem quiet (t : Nat) (l : t<deadline z) : ¬detector.fires (run (watch z) t) := by
  rw [installed]
  exact mount.before (signal z).2 _ l

def task (p : Table m) (c : Ray.State m) : Job m := ⟨p,c.pc,Six.input c.x c.y⟩

theorem machine (p : Table m) (c : Ray.State m) :
    let j := task p c
    let u := Two.step p c
    (record j).1=u.pc ∧ data (record j).2=digit (Prime.pack u.x u.y) ∧
      (detector.eventually (watch j) ↔ Two.stopped p u) ∧
      (detector.fires (run (watch j) (deadline j)) ↔ Two.stopped p u) := by
  have v : Allowed (task p c).xs := digits (initial c.x c.y)
  obtain ⟨e,h,_⟩ := Finite.record p c 1
  dsimp only
  rw [result _ v,fired _ v,onTime _ v]
  have a : Finite.stopped p (Finite.step p (c.pc,Six.input c.x c.y)) ↔
      Two.stopped p (Two.step p c) := by
    change p (iterateSource (Finite.step p) (Finite.initial c) 1).1=.halt ↔ _
    rw [e]
    rfl
  exact ⟨e,h,a,a⟩

end Rule30.Two.Six.Final
