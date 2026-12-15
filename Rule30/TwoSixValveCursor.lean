import Rule30.TwoSixValveEchoLoop

/-!
An addressed arithmetic sweep. The two positions are maintained by
the caller. No step searches for a sentinel, reconstructs a record
or decodes the program. Only the current source digit, its right
neighbor and the existing header and writer sites are read.
-/
namespace Rule30.Two.Six.Valve.Cursor
open Ray.Field (Board)
open Log (Holds address cell)
open Relay (Port Stage)

def label (s : Board) (o j : Nat) : Nat → Board
  | 0 => s
  | k+1 => label (paint s (address o j) (Log.target 6) 6) o (j+1) k

def port (s : Board) (o j : Nat) (mode : Mode) (a b c : Nat) : Port :=
  let q := ALU.route mode a b c
  let k := ALU.Latch.mk o j (q.lo.time s) (q.mi.sample s) (q.hi.sample s)
  ⟨k.push (ALU.give s q),k.start,k.mi,k.hi⟩

def stage (s : Board) (o j : Nat) (mode : Mode) (i n : Nat) :=
  let b := cell s o i
  let c := if n=0 then 0 else cell s o (i+1)
  Stage.mk (port s o j mode 0 b c) o mode b (i+1) n

def flow (s : Board) (o j : Nat) (mode : Mode) (a i : Nat) : Nat → Board
  | 0 => (port s o j mode a 0 0).row
  | k+1 =>
    let b := cell s o i
    let c := if k=0 then 0 else cell s o (i+1)
    let t := (port s o j mode a b c).row
    flow t o (j+1) mode b (i+1) k

def finish (q : Stage) (j : Nat) (e : Bool) :=
  flow (q.out.finish e) q.offset (j+1) q.mode q.previous q.next q.remain

variable {s : Board} {o a b : Nat} {w xs tail : List Nat}

theorem label_eq (h : Holds s o w) (k : Nat) :
    label s o w.length k=Log.send s o (List.replicate k 6) := by
  induction k generalizing w s with
  | zero => rfl
  | succ k ih =>
    have y := ih (h.write (by decide : 6<7))
    rw [List.length_append,List.length_singleton] at y
    rw [label,List.replicate_succ,Log.send_cons,←y,Log.write,Log.delay,h.limit]
    rfl

theorem port_eq (h : Holds s o w) (mode : Mode) (a b c : Nat) :
    port s o w.length mode a b c=Relay.port s o mode a b c := by
  simp only [port,Relay.port,ALU.hold,h.limit]

theorem stage_eq (h : Holds s o w) (mode : Mode) (i n : Nat) :
    stage s o w.length mode i n=Relay.stage s o mode i n := by
  simp only [stage,Relay.stage,port_eq h]

theorem digits (h : Holds s o (w++(b::xs)++tail)) :
    cell s o w.length=b ∧ (if xs.length=0 then 0 else cell s o (w.length+1))=data xs 0 := by
  constructor
  · rw [h.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (Nat.le_refl _)]
    simp
  cases xs with
  | nil => rfl
  | cons c xs =>
    rw [if_neg (by simp),h.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp [data,Nat.add_sub_cancel_left]

theorem flow_eq (h : Holds s o (w++xs++tail)) (g : Allowed xs) (u : a<6)
    (mode : Mode) (r : Head s) (l : 10≤address o (w++xs++tail).length) :
    flow s o (w++xs++tail).length mode a w.length xs.length=
      ALU.flow s o mode a w.length xs.length := by
  induction xs generalizing w tail s a with
  | nil =>
    rw [List.length_nil,flow,ALU.flow,port_eq h]
    rfl
  | cons b xs ih =>
    have y : b<6 := g 0
    have z : data xs 0<6 := g 1
    let d := gate mode a b (data xs 0)
    have v : d<7 := Nat.lt_trans (bounded mode u y) (by decide)
    have p : Holds (Log.write s o d) o ((w++[b])++xs++(tail++[d])) := by
      simpa only [List.append_assoc,List.singleton_append] using h.write v
    have e : ((w++[b])++xs++(tail++[d])).length=(w++(b::xs)++tail).length+1 := by
      simp only [List.length_append,List.length_cons,List.length_singleton,List.length_nil];omega
    have k : 10≤address o ((w++[b])++xs++(tail++[d])).length := by
      rw [e];unfold address at l ⊢;omega
    have f := ih p (fun j => g (j+1)) y (r.after h.good _) k
    rw [e,show (w++[b]).length=w.length+1 by simp] at f
    have t : (port s o (w++(b::xs)++tail).length mode a b (data xs 0)).row=Log.write s o d := by
      rw [port_eq h]
      exact ALU.put_eq h l r mode u y z
    rw [List.length_cons,flow,ALU.flow,(digits h).1,(digits h).2,t,ALU.put_eq h l r mode u y z]
    exact f

end Rule30.Two.Six.Valve.Cursor
