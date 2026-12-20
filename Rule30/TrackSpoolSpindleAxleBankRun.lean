import Rule30.TrackSpoolSpindleAxleBank

/-!
Consume any command prefix from the generated register. The raw datum
is observable at a fixed place before consumption. The suffix is a
genuine weighted tape on the very same orbit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open Weighted (Op Q cells)
open Square (duration finish)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

def lead : List Op := [0,1]
def exit : List Op := [Weighted.pad,2]
def script (w : List Entry) := lead ++ (code w ++ exit)
def beginTime := 432
def endTime := 228
def start (j : Int) := j-652
def stop (j : Int) := j-346
def raw (x : Row) (j : Int) := x (j+8)
def State (x : Row) (j : Int) (b : Bool) (w : List Entry) :=
  Weighted.Ready x j (key b) (code w ++ exit)

variable {x : Row} {j : Int} {q : Q} {b : Bool} {u v : List Op}
  {e : Entry} {w p r : List Entry}

theorem splitTape (u : List Op) (s : Weighted.Tape x j (u++v)) :
    Weighted.Tape x (j-↑(cells u)) v := by
  induction u generalizing j with
  | nil => simpa [cells] using s
  | cons c u ih =>
    rw [List.cons_append,Weighted.Tape] at s
    rw [cells,show j-↑(Weighted.width c+cells u:Nat)=j-↑(Weighted.width c)-↑(cells u) by omega]
    exact ih s.2

theorem consume (u : List Op) (s : Weighted.Ready x j q (u++v)) :
    Weighted.Ready (frame x (duration u q)) (j-↑(cells u)) (finish u q) v := by
  have a : Weighted.Ready (run x (duration u q)) (j+↑(duration u q)-↑(cells u)) (finish u q) v := by
    induction u generalizing x j q with
    | nil => simpa [duration,finish,cells,run] using s
    | cons c u ih =>
      have h := ih s.next
      rw [←run_add] at h
      rw [duration,cells,finish,show j+↑(12*Weighted.units c q + duration u (Weighted.act c q))-
        ↑(Weighted.width c+cells u)=j+↑(12*Weighted.units c q)-↑(Weighted.width c)+
        ↑(duration u (Weighted.act c q))-↑(cells u) by omega]
      exact h
  refine ⟨?_,?_⟩
  · have h := a.tape.shift (-↑(duration u q)) (y:=frame x (duration u q))
      (by intro i _; rw [frame,show i+ -↑(duration u q)+↑(duration u q)=i by omega])
    rwa [show j+↑(duration u q)-↑(cells u)+ -↑(duration u q)=j-↑(cells u) by omega] at h
  intro i l
  rw [frame,show j-↑(cells u)+↑i+↑(duration u q)=j+↑(duration u q)-↑(cells u)+↑i by omega]
  exact a.reg i l

theorem enter (s : Weighted.Ready x j (Ruler.pulse (!b)) (script w)) :
    State (frame x beginTime) (start j) b w := by
  have a := consume lead s
  rw [show duration lead (Ruler.pulse (!b))=beginTime by cases b <;> rfl,
    show cells lead=652 by rfl,
    show finish lead (Ruler.pulse (!b))=key b by cases b <;> rfl] at a
  exact a

theorem State.signal (h : State x j b w) : raw x j=b := by
  have g := h.reg 8 (by decide)
  rw [raw,show x (j+8)=(Packet.trit.state (key b)).testBit 8 from g.symm]
  cases b <;> rfl

theorem datum (s : Weighted.Tape x j (code (e::w)++v)) : x (read j)=e.2 := by
  rw [code,List.flatMap_cons,command,List.append_assoc,List.append_assoc] at s
  have a := splitTape (before e.1) s
  rw [List.cons_append,Weighted.Tape,(table e.1 e.2).1] at a
  have p := a.1 116 (by rw [(table e.1 e.2).2.2.1];decide)
  rw [(table e.1 e.2).2.2.2.1,(table e.1 e.2).2.2.1,
    show j-↑(672:Nat)-↑(326:Nat)+↑(116:Nat)=read j by unfold read;omega] at p
  exact p.symm

theorem State.datum (h : State x j b (e::w)) : x (read j)=e.2 := Bank.datum h.tape

theorem State.prefixRun (h : State x j b (p++r)) :
    State (frame x (time p.length)) (line j p.length) (eval p b) r := by
  unfold State at h
  rw [code,List.flatMap_append,←code,←code,List.append_assoc] at h
  have a := consume (code p) h
  rw [(execute p b).1,(execute p b).2,cost] at a
  exact a

theorem State.final (h : State x j b []) :
    Ready (frame x endTime) (stop j) (!b) := by
  have a := consume (v:=[]) exit h
  rw [show duration exit (key b)=endTime by cases b <;> rfl,
    show cells exit=346 by rfl,
    show finish exit (key b)=Ruler.pulse (!b) by cases b <;> rfl] at a
  exact a

theorem State.out (h : State x j b w) :
    Ready (frame x (time w.length+endTime)) (stop (line j w.length)) (!(eval w b)) := by
  rw [Ruler.add]
  exact (State.prefixRun (p:=w) (r:=[]) (by simpa using h)).final

end Rule30.TrackSpool.Spindle.Axle.Bank
