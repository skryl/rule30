import Rule30.ForwardLoomBobbinExitPath

/-! The counter on a1 reads a0 at stage zero. Starting that reading
one position late puts its high command at phase three. The five
following sweeps expose the two paths to a common suffix program. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
open Action (act below)
set_option Elab.async false

def packed (a : Bool) : Tape :=
  [1] ++ row 0 ++ ((if a then [] else [2]) ++ List.replicate 509 2) ++
    row 3 ++ (row 2 ++ row 1) ++ (if a then [1] else [])

theorem unpack (a : Bool) : children (packed a)=cell 0 false (a,true) := by
  have s (n : Nat) : children (List.replicate n 2)=copies X n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,children,List.flatMap_cons,←children,ih]
      rfl
  have z (n : Nat) : copies [] n=[] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [copies,ih];rfl
  have j (u v : Tape) : children (u++v)=children u++children v := List.flatMap_append
  simp only [packed,j,s,cell,lead,middle,back,stock,slot,head,Bool.not_true,Bool.false_eq_true,↓reduceIte,z,List.append_nil]
  cases a <;> rfl

def digits (a : Bool) := (scan 1 (cell 0 false (a,true))).ones

def trace : Tape → Tape → Tape
  | [],_ => []
  | p::s,u =>
    let v := Exact.sendFast p u
    v.write::trace s v.ones

theorem trace_eq (s u : Tape) : trace s u=act u s := by
  induction s generalizing u with
  | nil => rfl
  | cons p s ih => rw [trace,Exact.sendFast.eq,act,ih]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem paths (a : Bool) : act (digits a) (inlet a)=outlet a := by
  rw [digits,←unpack,←send,←Exact.sendFast.eq,←trace_eq]
  cases a <;> decide +kernel

def rest (a : Bool) := below (digits a) (inlet a)

theorem choose (a : Bool) (u v : Tape) :
    turns ⟨4,digits a++program u v⟩ 5=⟨last a,rest a++(if a then v else u)⟩ := by
  have h := branch a u v
  have g : (4 : Digit)::act (program u v) (outlet a)=inlet a++[last a] := by
    rw [h.1]
    cases a <;> rfl
  have e := Scale.joined (paths a) g
  rw [h.2,show (inlet a).length=5 by cases a <;> rfl] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
