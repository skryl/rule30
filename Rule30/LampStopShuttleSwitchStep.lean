import Rule30.LampStopShuttleSwitchRun

/-!
Every logical letter begins with a high ticket. Its two leading
swaps consume the current register and write a new cursor. The
remaining fourteen commands read the result, apply the selected
letter and leave the next register in the same physical format.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def entry (b : Bool) := instruction true ++ instruction b
def rest (b : Bool) : Commands := [0,0,0,2,0,1]++instruction b
def queue (w : Word) (u : Commands) := w.flatMap entry ++ u
def following (p b : Bool) := if b then p else !p
def visit (p : Bool) : Word → Bool
  | [] => p
  | b::w => visit (following p b) w
def site (l : Nat) (u : Commands) := origin (14+(16*l+u.length))+116
def cut (x : Row) (l : Nat) (u : Commands) (t : Nat) : Row :=
  if t<218 then run x t else run (flip (run x 218) (site l u)) (t-218)

variable {x : Row} {u : Commands} {p b : Bool} {w a : Word}

theorem split (b : Bool) (w : Word) (u : Commands) :
    queue (b::w) u=0::0::(rest b++queue w u) := by
  rw [queue,List.flatMap_cons,List.append_assoc,←queue]
  rfl

theorem size (w : Word) (u : Commands) : (queue w u).length=16*w.length+u.length := by
  induction w with
  | nil => simp [queue]
  | cons b w ih =>
    rw [split,List.length_cons,List.length_cons,List.length_append,rest,
        List.length_append,Shuttle.size,ih,show (b::w).length=w.length+1 from rfl,
        show ([0,0,0,2,0,1]:Commands).length=6 from rfl]
    omega

theorem act (p b : Bool) :
    trit.execute (stateBit p) (rest b)=stateBit (following p b) := by
  cases p <;> cases b <;> decide +kernel

theorem change (p b : Bool) : following (!p) b=(!following p b) := by
  cases p <;> cases b <;> rfl

theorem opposite (p : Bool) (w : Word) : visit (!p) w=(!visit p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rw [visit,change,ih,←visit]

theorem action (p : Bool) (w : Word) :
    trit.execute (stateBit p) (w.flatMap entry)=stateBit (visit p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,Machine.execute_append,
      show trit.execute (stateBit p) (entry b)=stateBit (following p b) by
        cases p <;> cases b <;> decide +kernel,ih,visit]

theorem Live.drop (h : Live x (stateBit p) (queue (a++w) u)) :
    Live (run x (3456*a.length)) (stateBit (visit p a)) (queue w u) := by
  rw [queue,List.flatMap_append,List.append_assoc,←queue] at h
  have v := h.skip
  have eq : (a.flatMap entry).length=16*a.length := by
    simpa [queue] using size a []
  rw [action,eq,show 216*(16*a.length)=3456*a.length by omega] at v
  exact v

theorem Live.normal (h : Live x (stateBit p) (queue (b::w) u)) :
    Live (run x 3456) (stateBit (following p b)) (queue w u) :=
  Live.drop (a:=[b]) h

theorem Live.cursor (h : Live x (stateBit p) (queue (b::w) u)) :
    let j := site w.length u
    run x 216 j=false ∧ run x 217 j=false ∧ run x 218 j=p := by
  rw [split] at h
  have v := h.generated
  rw [List.length_append,size,show (rest b).length=14 by rw [rest,List.length_append,Shuttle.size];rfl] at v
  exact v

theorem Live.edited (h : Live x (stateBit p) (queue (b::w) u)) :
    Live (cut x w.length u 3456) (stateBit (!following p b)) (queue w u) := by
  rw [split] at h
  have r : (rest b).length=14 := by rw [rest,List.length_append,Shuttle.size];rfl
  have l : (rest b++queue w u).length=14+(16*w.length+u.length) := by
    rw [List.length_append,size,r]
  have v := (h.cross (by rw [l];omega)).skip
  rw [act,change,l,r] at v
  rw [cut,if_neg (by decide),show 3456-218=214+216*14 by decide,run_add]
  exact v

theorem later (x : Row) (l : Nat) (u : Commands) (t : Nat) :
    cut x l u (3456+t)=run (cut x l u 3456) t := by
  rw [cut,cut,if_neg (by omega),if_neg (by decide),←run_add,show 3456+t-218=3456-218+t by omega]

end Rule30.LampStop.Shuttle.Switch
