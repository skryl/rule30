import Rule30.LampStopBankBroadcast
import Rule30.GridRevisitPhaseWheelPeriod

/-!
One bank can launch another. After all the symbol actions, write
the resulting high bit into low and clear high. The next command
receives this pair as ordinary physical input. A fixed bank can
repeat on periodic stock, with no bound on the number of rounds.
-/
namespace Rule30.LampStop.Bank.Loop
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
open Wheel (Feed At Op)
set_option Elab.async false
set_option maxHeartbeats 2200000

def seed (p : Bool) : Q := ⟨p,false⟩
def emit (v : List Action) (p : Bool) := (scan (seed p) v).hi
def relay (i : Fin 4) := pack (seed (unpack i).hi)
def program (v : List Action) := orders v ++ Wheel.compile relay
def slots (v : List Action) := (program v).length
def feed (v : List Action) : Feed := fun k => ((program v)[k%slots v]?).getD .increment
def index (v : List Action) (n : Nat) := slots v*n
def atTime (v : List Action) (n : Nat) := 2647*index v n
def location (v : List Action) (n : Nat) := -(935*↑(index v n):Int)
def Frame (x : Row) (v : List Action) (n : Nat) (p : Bool) :=
  At x (feed v) (index v n) (location v n) (pack (seed p))
def Fits (f : Feed) (n : Nat) (u : List Op) := ∀i,∀h:i<u.length,f (n+i)=u[i]

theorem size (v : List Action) : slots v=8*v.length+8 := by
  rw [slots,program,List.length_append,count,Wheel.size]

theorem sends (v : List Action) (p : Bool) :
    Wheel.execute (program v) (pack (seed p))=pack (seed (emit v p)) := by
  rw [program,append,act,Wheel.correct,relay,inverse];rfl

theorem periodic (v : List Action) : Wheel.Repeats (feed v) 0 (slots v) := by
  refine ⟨by rw [size];omega,?_⟩
  intro i _
  rw [feed,feed,Nat.add_mod_right]

theorem available (v : List Action) (n : Nat) :
    Fits (feed v) (index v n) (program v) := by
  intro i h
  rw [feed,index,Nat.mul_add_mod,slots,Nat.mod_eq_of_lt h,List.getElem?_eq_getElem h]
  rfl

variable {x : Row} {v : List Action} {p : Bool} {n : Nat}
  {f : Feed} {s : Fin 4} {u r : List Op} {op : Op} {j : Int}

theorem Fits.left (h : Fits f n (u++r)) : Fits f n u := by
  intro i l
  rw [h i (by rw [List.length_append];omega),List.getElem_append_left l]

theorem Fits.first (h : Fits f n (op::u)) : f n=op := h 0 (by simp)

theorem Fits.rest (h : Fits f n (op::u)) : Fits f (n+1) u := by
  intro i l
  rw [show n+1+i=n+(i+1) by omega,h (i+1) (by rw [List.length_cons];omega)]
  rfl

theorem take (h : Fits f n u) (a : At x f n j s) :
    At (run x (2647*u.length)) f (n+u.length) (j-935*↑u.length) (Wheel.execute u s) := by
  induction u generalizing x n j s with
  | nil => simpa only [List.length_nil,Nat.mul_zero,run,Nat.add_zero,Int.natCast_zero,
      Int.mul_zero,Int.sub_zero,Wheel.execute]
  | cons op u ih =>
    have e := a.next
    rw [h.first] at e
    rw [List.length_cons,show 2647*(u.length+1)=2647+2647*u.length by omega,run_add,
      show n+(u.length+1)=n+1+u.length by omega,
      show j-935*↑(u.length+1:Nat)=j-935-935*↑u.length by omega,Wheel.execute]
    exact ih h.rest e

theorem here (h : Frame x v n p) : run x 117 (location v n-3)=p ∧
    run x 117 (location v n-2)=true := by
  have w := Wheel.Edit.slot (op:=feed v (index v n))
    (w:=Wheel.stock (feed v) (index v n+1) (location v n-935)) h.1
    (fun i l => (h.2 i l).trans (Wheel.arranged _ _ _ i l))
  rw [low] at w
  exact ⟨w.1,w.2.1.trans (by cases p <;> rfl)⟩

theorem raw (h : Frame x v n p) :
    let i := 21176*v.length+35
    let j := location v n-7480*↑v.length
    let q := scan (seed p) v
    run x i (j+34)=q.lo ∧ run x i (j+33)=q.hi := by
  have a := available v n
  rw [program] at a
  have r := take a.left h
  obtain ⟨d,w⟩ := r
  have z := Wheel.Raw.active d (fun i l => (w i l).trans (Wheel.arranged _ _ _ i l))
  obtain ⟨b,c⟩ := z.shows
  rw [act,high,count,←Nat.mul_assoc,←run_add,Int.natCast_mul,←Int.mul_assoc] at b
  rw [act,low,count,←Nat.mul_assoc,←run_add,Int.natCast_mul,←Int.mul_assoc] at c
  exact ⟨c,b⟩

theorem next (h : Frame x v n p) :
    Frame (run x (2647*slots v)) v (n+1) (emit v p) := by
  have z := take (available v n) h
  rw [sends,←slots,show index v n+slots v=index v (n+1) by rw [index,index,Nat.mul_succ],
    show location v n-935*↑(slots v)=location v (n+1) by unfold location index;rw [Nat.mul_succ];omega] at z
  exact z

end Rule30.LampStop.Bank.Loop
