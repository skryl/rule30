import Rule30.LampStopShuttleSwitch

/-!
An arbitrary trit stream remains fully well formed after the two
leading swap commands and a single-cell cursor comparison. Neither
the command nor its successor needs to be the final packet.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
set_option Elab.async false
set_option maxHeartbeats 2300000

def two (w : Nat → Fin 3) := Machine.stream [0,0] w
def altered (x : Row) (j : Int) := flip (run x 218) (j+116)
def exitRow (x : Row) (j : Int) := run (altered x j) 214

variable {x : Row} {j : Int} {p : Bool} {w : Nat → Fin 3}

theorem second (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    Has (run x 216) (j-216) 343 (Sail.entire (!p)) := by
  have first : Has x (j-106) 342 (Sail.entering (!p)) := by
    have a : Has x (j-106) 326 (trit.command 0) := by
      rw [show j-106=trit.start (j+220) 0 by
        change _=j+220-326*(0+1);omega]
      exact h.tape 0
    rw [Sail.entering,Bool.not_not]
    exact a.append (m:=16) (b:=trit.state (stateBit p)) (by
      rw [show j-106+↑(326:Nat)=j+220 by omega]
      exact h.reg)
  have q := Sail.extra (p:=!p) (viewHas (j-1) (-105)
    (by rw [show j-1+ -105=j-106 by omega];exact first))
  rw [viewRun] at q
  have a := unview q
  rw [show j-1+111=j+110 by omega] at a
  have b : Has (run x 216) (j-216) 326 (trit.command 0) := by
    rw [show j-216=trit.start (j+220+↑trit.ticks-↑trit.width) 0 by
      change _=j+220+216-326-326*(0+1);omega]
    exact (h.next trit_valid).tape 0
  exact b.append (b:=Sail.extended (!p)) (m:=17) (by
    rw [show j-216+↑(326:Nat)=j+110 by omega]
    exact a)

theorem normal (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    trit.Ready (run x 432) j (stateBit p) w := by
  have q := Machine.Ready.execute (u:=[0,0]) h trit_valid
  rw [show trit.position (j+220) ([0,0]:Commands).length=j by
        change j+220+2*((216:Int)-326)=_;omega,
      show trit.execute (stateBit p) [0,0]=stateBit p by cases p <;> rfl] at q
  exact q

theorem cursor (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    run x 218 (j+116)=p := by
  have a := (release (second h)).1
  rw [←run_add,Bool.not_not] at a
  exact a

theorem west (h : trit.Ready x (j+220) (stateBit p) (two w))
    (t : Nat) (l : t≤214) (i : Int) (a : i<j-214+↑t) :
    run (altered x j) t i=run x (218+t) i := by
  have v := (release (second h)).2.1 t l i a
  rw [←run_add,←run_add] at v
  exact v

theorem alternate (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    trit.Ready (exitRow x j) j (stateBit (!p)) w := by
  constructor
  · have a := (release (second h)).2.2
    rw [←run_add x 216 2] at a
    exact a
  intro k i l
  have r : trit.start j k+↑i<j-214+↑(214:Nat) := by
    change j-326*(↑k+1)+↑i<_
    change i<326 at l
    omega
  rw [exitRow,west h 214 (by decide) _ r]
  exact (normal h).tape k i l

end Rule30.LampStop.Shuttle.Switch
