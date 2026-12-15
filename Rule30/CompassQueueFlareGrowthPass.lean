import Rule30.CompassQueueFlareGrowth

/-! A factor of two in the number of initial four-symbol groups
buys one more complete generation. Each such pass replaces two
groups by three. Odd group count brings the flag into phase three. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open Pulse (Word)
open CTS (Config initial next)
open Focus.Path (state plus)

def visits : Nat → Nat → Nat
  | 0,m => m+1
  | d+1,m => 2^(d+1)*m+1+visits d (3*m)

def active (d : Nat) := 3*3^d
def rounds (d : Nat) := visits d 1+active d/2
def steps (d : Nat) := 4*rounds d+3
def input (d : Nat) (b : Bool) := tape false (2^d) b
def terminal (w : Word) : Config program := ⟨target.mark,w⟩
def reported (d : Nat) := true::false::false::pairs (3*(active d/2+1))

theorem lower (d m : Nat) : 2^d*m+1≤visits d m := by
  cases d <;> simp [visits]

theorem starts (d : Nat) : 2^d+1≤rounds d := by
  have g := lower d 1
  rw [Nat.mul_one] at g
  unfold rounds
  omega

theorem odd (d : Nat) : active d%2=1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show active (d+1)=active d*3 by unfold active;rw [Nat.pow_succ,Nat.mul_assoc]]
    omega

theorem passes (d m : Nat) (x : Bool) :
    Route (tape x (2^d*m) true) (4*visits d m)
      (begin (pairs (3*(3^d*m))++flag true)) := by
  induction d generalizing m x with
  | zero =>
    simp only [visits,Nat.pow_zero,Nat.one_mul]
    exact generation x m true
  | succ d ih =>
    rw [visits,Nat.mul_add]
    apply (generation x (2^(d+1)*m) true).then
    rw [show 3*(2^(d+1)*m)=2*(2^d*(3*m)) by
        rw [Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm 3 2,Nat.mul_left_comm 3 (2^d)],
      twin,show 3^(d+1)*m=3^d*(3*m) by rw [Nat.pow_succ,Nat.mul_assoc]]
    exact ih _ true

theorem generated (d : Nat) :
    Route (input d true) (4*visits d 1) (begin (pairs (active d)++flag true)) := by
  have g := passes d 1 false
  rw [Nat.mul_one,Nat.mul_one] at g
  exact g

theorem three (x : Bool) (w : Word) :
    Route (true::false::x::w) 3 (terminal (w++out)) := by
  constructor
  · cases x <;> simp [atStep,state,terminal,initial,iterateSource,next,program,target,out] <;> decide
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro z;cases z),fun v => (by have e : (0:Nat)=3 := congrArg Fin.val v.1;omega)⟩
  · exact ⟨(by intro z;cases z),fun v => (by have e : (1:Nat)=3 := congrArg Fin.val v.1;omega)⟩
  exact ⟨(by intro z;cases z),fun v => (by have e : (2:Nat)=3 := congrArg Fin.val v.1;omega)⟩

theorem promote (d : Nat) :
    Route (pairs (active d)++flag true) (4*(active d/2)+3) (terminal (reported d)) := by
  let z := active d/2
  have a := odd d
  rw [show active d=2*z+1 by unfold z;omega,append,twin,List.append_assoc,
    show (2*z+1)/2=z by omega]
  apply (rotate true z (pairs 1++flag true)).then
  have e := three false (true::false::false::pairs (3*z))
  rw [List.cons_append,List.cons_append,List.cons_append,more] at e
  exact e

theorem positive (d : Nat) :
    Route (input d true) (steps d) (terminal (reported d)) := by
  rw [steps,rounds,Nat.mul_add,Nat.add_assoc]
  exact (generated d).then (promote d)

theorem firstMark (d : Nat) :
    (∀ i<steps d,Active (atStep (input d true) i)) ∧
      target.marked (atStep (input d true) (steps d)) :=
  ⟨(positive d).2,by rw [(positive d).1];exact ⟨rfl,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
