import Rule30.QueueDialVote

/-!
A nine-phase cyclic tag program. In each of three pairs of commands
exactly one symbol is appended. The positions of the three fresh
symbols at launch 8 are independent of the choices. The other six
symbols are also fresh.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Compass.Pulse (Word)
open Flare.Focus.Path (plus live)

def machine : CTS.Program := ⟨9,by decide,fun i =>
  match i.val with
  | 1 | 4 | 6 => [true]
  | 2 => [true,true,true,true]
  | 5 => [false,true]
  | _ => [false]⟩

def tape (v : Bits) : Word := [!v.c,v.c,true,v.b,!v.b,true,!v.a,v.a]
def output (v : Bits) : Word := [v.c,true,true,true,true,!v.b,false,true,!v.a]
def start (v : Bits) := CTS.initial machine (tape v)
def state (v : Bits) (k : Nat) := iterateSource CTS.next (start v) k
def duration (v : Bits) := Binary.age 8 (output v)-Binary.age 0 (tape v)
def date (v : Bits) := 208*duration v
def offset (v : Bits) := 208*(131200*v.a.toNat+16368*v.b.toNat+510*(!v.c).toNat)
def horizon := 102133200

variable (v : Bits)

theorem generated :
    (state v 2).tape=(tape v).drop 2++[v.c] ∧
    (state v 5).tape=(tape v).drop 5++[v.c,true,true,true,true,!v.b] ∧
    (state v 8).tape=output v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem whenRead : Binary.elapsed machine (tape v) 8=duration v := by
  change Binary.age 8 (state v 8).tape-_=_
  rw [(generated v).2.2]
  rfl

theorem timing : offset v+date v=horizon ∧
    Binary.age 0 (tape v)+duration v=Binary.age 8 (output v) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem persists {s : CTS.Config machine} (q : CTS.halted s) (n : Nat) :
    CTS.halted (iterateSource CTS.next s n) := by
  have e : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at q
      rw [q];rfl
  induction n with
  | zero => exact q
  | succ n ih => rw [iterateSource,e];exact ih

theorem here : live machine (tape v) 9 := by
  intro i l q
  have y := persists q (8-i)
  rw [Flare.Focus.Path.state,←plus,show i+(8-i)=8 by omega] at y
  change (state v 8).tape=[] at y
  rw [(generated v).2.2] at y
  exact List.cons_ne_nil _ _ y

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem tested :
    (v.result=true → (state v 118).tape=[]) ∧
    (v.result=false → (state v 96).tape≠[] ∧
      (state v 96).phase=(state v 114).phase ∧
      (state v 96).tape=(state v 114).tape) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem drain (p : v.result=true) : CTS.halted (state v 118) := (tested v).1 p

theorem cycle (q : v.result=false) : state v 114=state v 96 := by
  have u := ((tested v).2 q).2
  revert u
  generalize state v 96=x
  generalize state v 114=y
  cases x;cases y
  simp;intros;subst_vars;simp

theorem regenerate (q : v.result=false) (n : Nat) :
    state v (96+18*n)=state v 96 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,state,plus,←state,ih,state,←plus]
    exact cycle v q

theorem forever (q : v.result=false) (i : Nat) : ¬CTS.halted (state v i) := by
  intro h
  have a := persists h (96+17*i)
  rw [state,←plus,show i+(96+17*i)=96+18*i by omega,←state,regenerate _ q] at a
  exact ((tested v).2 q).1 a

theorem verdict : Halts CTS.next CTS.halted (start v) ↔ v.result=true := by
  cases q : v.result with
  | false => exact iff_of_false (fun ⟨i,h⟩ => forever v q i h) (by decide)
  | true => exact iff_of_true ⟨_,drain v q⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
