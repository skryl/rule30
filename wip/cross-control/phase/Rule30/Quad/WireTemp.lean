import Rule30.Quad.WireWord

/-!
Parse a finite controller prefix for any stationary shuttle. Each
block consumes exactly one period's worth of bits.
-/
namespace Rule30.Quad.WireWord
open Plan.Packed
open Motion (Tape Script)
open Shuttle (Stage)

def ident : Parser := fun _ a => (true,a)

theorem skip {v : Tape} {n a : Nat} (e : 0<n)
    (h : Known v n (join 1 (n-1) a 1)) :
    Known (Motion.skip v) (n-1) a := by
  intro i hi
  have k := join_left (x:=a) (y:=1) (show 0<1 by decide) hi
  simp only [bit,Nat.one_mul,Nat.add_zero] at k
  rw [←k,h i (by omega),Motion.skip,show n-1-1-i+1=n-1-i by omega]

def jump : Parser := fun n a =>
  let r := play ReturnMemory.forward n a
  (r.1,join 1 (n-10) r.2 1)

theorem jumping : valid ReturnMemory.launch 9 1 jump := by
  intro v n a size ok h
  apply emit ReturnMemory.forward (v:=Motion.skip v) _ ok
  · change Known (Motion.skip v) (n-10) _
    have t : Known v (n-9) (join 1 (n-10) (play ReturnMemory.forward n a).2 1) := h
    rw [show n-10=n-9-1 by omega] at t ⊢
    exact skip (by omega) t
  change 10+0≤n
  omega

def steps : Nat → Parser
  | 0 => ident
  | m+1 => bind 9 jump (steps m)

theorem leaving (m : Nat) :
    valid (fun v => ReturnMemory.departing v m) (9*m) 1 (steps m) := by
  induction m with
  | zero => intro v n a _ _ h;exact h
  | succ m ih =>
    rw [steps,show 9*(m+1)=9+9*m by omega]
    exact jumping.bind ih (by omega)

def trip (m : Nat) :=
  bind 28 front (bind (9*m) (steps m) (play Flight.receive))

def cost (m : Nat) := 28+(9*m+8)

theorem travels (m : Nat) : valid (Shuttle.line m) (cost m) 0 (trip m) := by
  exact send.bind ((leaving m).bind (emit Flight.receive) (by decide)) (by omega)

def returns : Nat → Parser
  | 0 => ident
  | n+1 => bind 36 (trip 0) (returns n)

theorem returning (n : Nat) :
    valid (Shuttle.inward n) (36*n) 0 (returns n) := by
  induction n with
  | zero => intro v n a _ _ h;exact h
  | succ n ih =>
    rw [returns,show 36*(n+1)=cost 0+36*n by unfold cost;omega]
    exact (travels 0).bind ih (by omega)

def hops (n : Nat) := 14+(0+14*n)
