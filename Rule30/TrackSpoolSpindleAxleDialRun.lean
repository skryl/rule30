import Rule30.TrackSpoolSpindleAxleDialCode

/-!
Each operand starts at its fixed ray, is still there just before
the write, and becomes a control bit five ticks later. Its change
propagates through the actual remaining program.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Bank (Entry Opcode act eval raw start stop beginTime endTime)
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

def lead := Bank.lead.map Part.op
def exit := Bank.exit.map Part.op
def script (w : List Entry) := lead ++ (code w ++ exit)
def State (x : Row) (j : Int) (b : Bool) (w : List Entry) :=
  Start x j (key b) (code w ++ exit)
def move (j : Int) := j-2644
def alter (x : Row) (j : Int) :=
  HiddenTile.Cascade.set x (datum j) (!(x (datum j)))
def other (e : Entry) : Entry := (e.1,!e.2)
def lower (j : Int) (w : List Entry) := stop (line j w.length)

variable {x : Row} {j : Int} {b : Bool} {e : Entry} {p w r : List Entry} {v : Program}

theorem cut (l : Program) (s : Tape x j (l++v)) :
    Tape x (j-↑(cells l)) v := by
  induction l generalizing j with
  | nil => simpa [cells] using s
  | cons c l ih =>
    rw [List.cons_append,Tape] at s
    rw [cells,show j-↑(size c+cells l:Nat)=j-↑(size c)-↑(cells l) by omega]
    exact ih s.2

theorem enter (s : Start x j (Ruler.pulse (!b)) (script w)) :
    State (frame x beginTime) (Bank.start j) b w := by
  have a := Start.skip lead s
  rw [show time lead (Ruler.pulse (!b))=beginTime by cases b <;> rfl,
    show cells lead=652 by rfl,
    show finish lead (Ruler.pulse (!b))=key b by cases b <;> rfl] at a
  exact a

theorem State.signal (h : State x j b w) : Bank.raw x j=b := by
  have g := h.reg 8 (by decide)
  rw [Bank.raw,show x (j+8)=(Packet.trit.state (key b)).testBit 8 from g.symm]
  cases b <;> rfl

theorem literal (h : Tape x j (code (e::w)++v)) : x (datum j)=e.2 := by
  rw [code,List.flatMap_cons,command,List.append_assoc,List.append_assoc] at h
  have a := cut (firstOps e.1) h
  rw [List.cons_append,Tape,(table e.1).1] at a
  have f : Packet.Has x (j-↑(978:Nat)-↑(362:Nat)) 362 (word true e.2) := a.1
  have z := f 113 (by decide)
  rw [show j-↑(978:Nat)-↑(362:Nat)+↑(113:Nat)=datum j by unfold datum place site;omega] at z
  exact z.symm.trans (usable 0 true e.2).2.2

theorem State.prefixRun (h : State x j b (p++r)) :
    State (frame x (span p.length)) (line j p.length) (eval p b) r := by
  unfold State at h
  rw [code,List.flatMap_append,←code,←code,List.append_assoc] at h
  have a := Start.skip (code p) h
  rw [(execute p b).1,(execute p b).2,cost] at a
  exact a

theorem State.step (h : State x j b (e::w)) :
    State (frame x 1752) (move j) (act e b) w :=
  State.prefixRun (p:=[e]) h

theorem State.final (h : State x j b []) :
    Ready (frame x endTime) (stop j) (!b) := by
  have a := Start.skip (w:=[]) exit h
  rw [show time exit (key b)=endTime by cases b <;> rfl,
    show cells exit=346 by rfl,
    show finish exit (key b)=Ruler.pulse (!b) by cases b <;> rfl] at a
  exact ⟨a.tape,a.reg⟩

theorem State.out (h : State x j b w) :
    Ready (frame x (span w.length+endTime)) (lower j w) (!(eval w b)) := by
  rw [Ruler.add]
  exact (State.prefixRun (p:=w) (r:=[]) (by simpa using h)).final

theorem State.arm (h : State x j b (e::w)) :
    Start (frame x 648) (j-978) (which e.1 b)
      (.slot true e.2::(lastOps e.1++(code w++exit))) := by
  rw [State,code,List.flatMap_cons,command,List.append_assoc,List.append_assoc,
    List.cons_append] at h
  have a := Start.skip (firstOps e.1) h
  rw [(table e.1).1,((table e.1).2.2 b).1] at a
  exact a

theorem State.slot (h : State x j b (e::w)) :
    Seat (frame x 648) (place j) true e.2 (which e.1 b) := by
  rw [show place j=j-978-362 by unfold place;omega]
  exact h.arm.slot

theorem State.write (h : State x j b (e::w)) :
    x (datum j)=e.2 ∧ frame x 816 (datum j)=e.2 ∧ frame x 821 (datum j)=update e b := by
  have t := h.slot.kept
  have u := h.slot.read
  rw [←Ruler.add] at t u
  exact ⟨literal h.tape,t,u⟩

theorem State.reread (h : State x j b (e::w)) :
    State (frame (alter (frame x 821) j) 931) (move j) (act (other e) b) w := by
  have a := h.arm.replace (!e.2)
  have z := Start.skip (lastOps e.1) a
  have l := ((table e.1).2.2 b).2 (!e.2)
  have t : pin true (!e.2) (which e.1 b)=(!update e b) := by
    unfold update pin
    cases e.2 <;> simp
  rw [l.1,l.2,(table e.1).2.1,←Ruler.add,revised,←Ruler.add,t] at z
  rw [State,alter,h.write.2.2,show move j=j-978-362-↑(1304:Nat) by unfold move;omega,
    datum,show place j=j-978-362 by unfold place;omega]
  exact z

theorem State.trial (h : State x j b (e::w)) :
    Ready (frame (alter (frame x 821) j) (span (e::w).length+endTime-821))
      (lower j (e::w)) (!(eval (other e::w) b)) := by
  have a := h.reread.out
  rw [←Ruler.add,show 931+(span w.length+endTime)=span (e::w).length+endTime-821 by
      rw [List.length_cons]; unfold span;omega,
    show lower (move j) w=lower j (e::w) by
      unfold lower move stop line width;rw [List.length_cons];omega] at a
  exact a

end Rule30.TrackSpool.Spindle.Axle.Dial
