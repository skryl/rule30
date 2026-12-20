import Rule30.TrackSpoolQuotientLinkBoard
import Rule30.LampStopOctaveResume

/-!
At the slot completing a pair of survivors, the first high is an
input to the second high. Changing just that one cell clears the
later high and complements the phase of subsequent grouping, on the
unchanged schedule and with the original unread physical suffix.
-/
namespace Rule30.TrackSpool.Quotient.Link
open LampStop
open LampStop.Octave (Op Edge execute tape tape_append execute_append flow)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

def hit : Cell := ⟨.pair,true⟩
def trail : List Op := [.s34,.s34,.s34] ++ Octave.compile (restore .pair)
def rest (v : List Cell) := trail ++ body v ++ tail
def front (w : Tape) (u : List Cell) := header w ++ body u ++ Octave.compile (load hit)

theorem trail_size : trail.length=123 := by
  rw [trail,List.length_append,Octave.size]
  rfl

theorem trail_step : execute trail 1=pack 2 := by
  rw [trail,execute_append,Octave.correct]
  rfl

theorem front_size (w : Tape) (u : List Cell) : (front w u).length=8*w.length+120+244*u.length+120 := by
  rw [front,List.length_append,List.length_append,header_size,body_size,Octave.size]

theorem rest_size (v : List Cell) : (rest v).length=123+244*v.length+120 := by
  rw [rest,List.length_append,List.length_append,trail_size,body_size,tail_size]

theorem split (w : Tape) (u v : List Cell) (h : strip w=u++hit::v) :
    script w=front w u ++ .s34::rest v := by
  simp only [script,h,body,List.flatMap_append,List.flatMap_cons,place,front,rest,
    List.append_assoc]
  rfl

theorem front_step (w : Tape) (u : List Cell) (h : walk (enter w) u=0) :
    execute (front w u) 0=0 := by
  rw [front,execute_append,execute_append,header_read,body_step,h,Octave.correct]
  rfl

theorem rest_step (v : List Cell) (h : walk 0 v=0) : execute (rest v) 1=1 := by
  rw [rest,execute_append,execute_append,trail_step,body_step,tail_ok]
  have g := coupled 0 v
  rw [h] at g
  change walk 2 v=2 at g
  rw [g]
  decide

variable {x y : Row} {j : Int} {v : List Cell}

theorem dual (a : Edge x j .a 0)
    (u : ∀r,r<j → x r=tape j (.s34::rest v) y r) :
    run x 63 (j-4)=true ∧ run x 7167 (j-2452)=true := by
  have e : Op.s34::rest v=recover .pair ++ (body v ++ tail) := by
    rw [rest,List.append_assoc]
    rfl
  simp only [e,tape_append] at u
  exact from_probe a u

theorem swapped (a : Edge x j .a 0)
    (u : ∀r,r<j → x r=tape j (.s34::rest v) y r) :
    let z := Tap.changed x j
    run z 7104 (j-2452)=false ∧
    Edge (run z 440385) (j-151776) .a (pack 2) ∧
    ∀r,r<j-151776 → run z 440385 r=tape (j-151776) (body v ++ tail) y r := by
  simp only [rest,List.append_assoc,tape_append,tape] at u
  obtain ⟨k,g⟩ := Tap.exchange (u:=true) a u
  obtain ⟨d,z⟩ := flow k g
  rw [trail_size,←run_add,show j-1224-1224*↑(123:Nat)=j-151776 by omega] at d z
  rw [show execute trail (Tap.target true)=pack 2 from trail_step] at d
  refine ⟨?_,d,?_⟩
  · have l := g
    simp only [trail,List.cons_append,List.nil_append,tape] at l
    obtain ⟨p,m⟩ := Octave.step (x:=.s34) k l
    have e := Tap.shows (b:=true) p m
    rw [←run_add,←run_add,show j-1224-1224-4=j-2452 by omega] at e
    exact e
  · simp only [tape_append]
    exact z

end Rule30.TrackSpool.Quotient.Link
