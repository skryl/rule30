import Rule30.BobbinLogicReturnBroadcastWord

/-! Pending timers can be interleaved with earlier writes.
The invariant counts all stored units irrespective of which gaps
they occupy. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
open Drift (Sends)
open Reel (ticks ticks_add)
set_option Elab.async false

inductive Mix : Nat → List Tape → Tape → Prop where
  | bare (x : Nat) : Mix x [] (ticks 1 x)
  | push {x y : Nat} {w : Tape} {ws : List Tape} {u : Tape}
      (h : Mix y ws u) : Mix (x+y) (w::ws) (ticks 1 x++(w++u))

variable {x y : Nat} {w u v : Tape} {ls rs : List Tape}

theorem Mix.nil (a : Mix x [] u) : u=ticks 1 x := by cases a;rfl

theorem Mix.initial (ls : List Tape) : Mix 0 ls ls.flatten := by
  induction ls with
  | nil => exact .bare 0
  | cons w ws ih => exact .push (x:=0) ih

theorem Mix.pad (a : Mix y ls u) (x : Nat) : Mix (x+y) ls (ticks 1 x++u) := by
  cases a with
  | bare y => rw [←ticks_add];exact .bare _
  | @push z y w ws v h =>
    rw [←List.append_assoc,←ticks_add,←Nat.add_assoc]
    exact .push h

theorem Mix.join (a : Mix x ls u) (b : Mix y rs v) : Mix (x+y) (ls++rs) (u++v) := by
  induction a with
  | bare x => exact b.pad x
  | @push z m w ws t h ih =>
    rw [Nat.add_assoc,List.cons_append,List.append_assoc,List.append_assoc]
    exact .push ih

theorem Mix.split (a : Mix x (ls++w::rs) u) :
    ∃i j l r,x=i+j ∧ u=l++w++r ∧ Mix i ls l ∧ Mix j rs r := by
  induction ls generalizing u x with
  | nil =>
    rw [List.nil_append] at a
    cases a with
    | @push i j _ _ r h => exact ⟨i,j,_,r,rfl,(List.append_assoc ..).symm,.bare _,h⟩
  | cons t ls ih =>
    rw [List.cons_append] at a
    cases a with
    | @push z m _ _ v h =>
      obtain ⟨i,j,l,r,rfl,rfl,b,c⟩ := ih h
      exact ⟨z+i,j,_,_,Nat.add_assoc .. |>.symm,by simp only [List.append_assoc],.push b,c⟩

theorem Mix.pass {A : Type} {ts : List A} {g f : A → Tape} (t : Mode)
    (a : Mix x (ts.map g) u) (e : ∀z ∈ ts,Sends (wave t) (g z) (wave t) (f z)) :
    ∃v,Sends (wave t) u (wave t) v ∧ Mix (scale t*x) (ts.map f) v := by
  induction ts generalizing x u with
  | nil =>
    rw [List.map_nil] at a
    rw [a.nil]
    exact ⟨_,store _ _,.bare _⟩
  | cons z ts ih =>
    rw [List.map_cons] at a
    cases a with
    | @push i j _ _ _ h =>
      obtain ⟨v,p,m⟩ := ih h (fun z k => e z (List.mem_cons_of_mem _ k))
      rw [Nat.mul_add]
      exact ⟨_,(store i t).join ((e z (List.mem_cons_self ..)).join p),.push m⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
