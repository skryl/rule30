import Rule30.BobbinCascadeTrace

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

/-- A proposed nonempty sequence of write positions and queue data
must describe a real sequence of generations, all from a single tape. -/
def valid (z : Queue) := ∃s,stack z.phases.length s=z

def possible (p : Digit) (l u : Tape) (i : Nat) : Bool :=
  decide (stack (l.length+1) ⟨p,u.take i⟩ = ⟨p::l,u⟩)

def check (p : Digit) (l u : Tape) :=
  (List.range (u.length+1)).any (possible p l u)

theorem test (p : Digit) (l u : Tape) :
    check p l u=true ↔ valid ⟨p::l,u⟩ := by
  simp only [check,List.any_eq_true,possible,decide_eq_true_eq,valid,List.length_cons]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨_,e⟩
  rintro ⟨⟨q,v⟩,e⟩
  have a := e
  rw [stack] at a
  simp only [Queue.mk.injEq,List.cons.injEq] at a
  obtain ⟨⟨rfl,_⟩,rfl⟩ := a
  refine ⟨v.length,List.mem_range.mpr (by rw [List.length_append];omega),?_⟩
  rw [List.take_left]
  exact e

def size : Tape → Tape → Nat
  | [],_ => 0
  | p::ps,u => u.length+size ps (send p u).ones

theorem measured (n : Nat) (s : State) :
    size (stack n s).phases s.ones=(stack n s).data.length := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [stack,size,List.length_append]
    rw [←ih]
    rfl

theorem grow (ps u v : Tape) :
    size ps u+(if ps=[] then 0 else v.length) ≤ size ps (u++v) := by
  induction ps generalizing u v with
  | nil => simp [size]
  | cons p ps ih =>
    simp only [size,send.append,pre,List.length_append,List.cons_ne_nil,if_false]
    have h := ih (send p u).ones (send (send p u).write v).ones
    omega

theorem unique (n : Nat) (s t : State) (g : stack (n+1) s=stack (n+1) t) :
    s=t := by
  have i := measured (n+1) s
  have j := measured (n+1) t
  rw [g,←j,stack] at i
  rcases s with ⟨p,u⟩
  rcases t with ⟨q,v⟩
  rw [stack,stack] at g
  simp only [Queue.mk.injEq,List.cons.injEq] at g
  obtain ⟨⟨rfl,_⟩,e⟩ := g
  let ps := (stack n (turn ⟨p,v⟩)).phases
  change size (p::ps) u=size (p::ps) v at i
  rcases List.append_eq_append_iff.mp e with ⟨w,h,_⟩|⟨w,h,_⟩
  · have b := grow (p::ps) u w
    simp only [List.cons_ne_nil,if_false] at b
    rw [←h,i] at b
    rw [h,List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil]
  have b := grow (p::ps) v w
  simp only [List.cons_ne_nil,if_false] at b
  rw [←h,i] at b
  rw [h,List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil]

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
