import Rule30.TrackSpoolSpindleAxleBankClock

/-!
The control of a record has one physical intervention site. Its two
settings expose both possible immediate transitions and every later
record with the changed register. The same operand bank is consumed.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open Weighted (Op Q cells)
open Square (finish duration)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def part (e : Entry) := (micro e.1).1 ++ data e.2 :: after e.1
def move (j : Int) := j-2954
def out (x : Row) (j : Int) := x (j+5)

theorem score : ∀f : Opcode,∀d : Bool,
    cells (part (f,d))=2934 ∧
    ∀b : Bool,duration (part (f,d)) (key b)=1944 ∧
      finish (part (f,d)) (key b)=key (calcBit f b d) := by
  decide +kernel

variable {x : Row} {j : Int} {b : Bool} {w p r : List Entry} {e : Entry}

theorem tailOne (e : Entry) (w : List Entry) :
    body (e::w)=part e++(code w++exit) := by
  rw [body,code,List.flatMap_cons,show command e=Weighted.pad::part e by rfl,
    List.cons_append,List.cons_append,List.tail_cons,List.append_assoc]
  rfl

theorem State.step (h : State x j b (e::w)) :
    State (frame x 1956) (move j) (act e b) w :=
  State.prefixRun (p:=[e]) (r:=w) h

theorem State.reread (h : State x j b (e::w)) (d : Bool) :
    State (frame (edit (frame x 2) j d) 1954) (move j) (act e d) w := by
  have a := h.replace d
  rw [tailOne] at a
  have t := consume (part e) a
  have z : duration (part e) (key d)=1944 ∧ finish (part e) (key d)=key (act e d) :=
    (score e.1 e.2).2 d
  rw [z.1,z.2,(score e.1 e.2).1,←Ruler.add,show j-20-↑(2934:Nat)=move j by unfold move;omega] at t
  exact t

theorem State.following (h : State x j b (e::(p++r))) (d : Bool) :
    State (frame (edit (frame x 2) j d) (1954+time p.length))
      (line (move j) p.length) (eval p (act e d)) r := by
  rw [Ruler.add]
  exact (h.reread d).prefixRun

theorem literalData (h : Weighted.Tape x j (script (p++e::w))) :
    x (read (line (start j) p.length))=e.2 := by
  rw [script,code,List.flatMap_append,←code,←code,List.append_assoc] at h
  have a := splitTape lead h
  have z := splitTape (code p) a
  rw [cost,show cells lead=652 by rfl] at z
  exact datum z

theorem outputBit (h : Ready x j (!b)) : out x j=b := by
  have m := h.reg 5 (by decide)
  rw [out,show x (j+5)=(Packet.trit.state (Ruler.pulse (!b))).testBit 5 from m.symm]
  cases b <;> rfl

theorem State.output (h : State x j b w) :
    Bank.out (frame x (time w.length+endTime)) (stop (line j w.length))=eval w b :=
  outputBit h.out

theorem State.changed (h : State x j b w) (d : Bool) :
    Bank.out (frame (edit (frame x 2) j d) (time w.length+endTime-2))
      (stop (line j w.length))=eval w d :=
  outputBit (h.trial d)

end Rule30.TrackSpool.Spindle.Axle.Bank
