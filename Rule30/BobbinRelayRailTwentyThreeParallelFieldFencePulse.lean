import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceTile

/-!
Repetition before the actual arrival, irrespective of the input
counter. All comparisons are made on two cells of the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def beat := (stack 1).reverse

def Echo (x : Tape) (t r : Nat) := steps x (t+12) r=steps x t r

theorem same (e : drop x n=drop y n) (p : Future x n u) (q : Future y n u)
    (l : t≤u.length) : drop (steps x t) n=drop (steps y t) n := by
  induction t generalizing x y u with
  | zero => exact e
  | succ t ih =>
    match u with
    | [] => simp at l
    | a::u =>
      rw [show t+1=1+t by omega,steps_add,steps_add y]
      obtain ⟨f,h⟩ := future_cons.mp p
      obtain ⟨g,k⟩ := future_cons.mp q
      apply ih _ h k (by simpa using l)
      change drop (steps x 1) n=drop (steps y 1) n
      rw [Repeat.before,Repeat.before,e]
      change fill (state (push x) n) (drop y n)=fill (state (push y) n) (drop y n)
      rw [f,g]

theorem cycle (p : Distance x n h) (d : drop x n=s) (a : Stable s) (l : j<h) :
    Future (steps x (12*j)) n beat ∧ drop (steps x (12*j)) n=s := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (by omega : j+1≤h)
  rw [e,Nat.add_assoc] at p
  exact ⟨p.split.2.split.1.future,p.split.1.stock d a⟩

theorem early (p : Distance x n h) (d : drop x n=s) (a : Stable s)
    (l : t+12≤12*h) (r : Nat) : Echo x t (n+r) := by
  by_cases f : 12∣t
  · obtain ⟨k,rfl⟩ := f
    obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (by omega : k+1≤h)
    rw [e] at p
    have y := p.split.1.stock d a
    have b := p.split.1.split.1.stock d a
    rw [Echo,show 12*k+12=12*(k+1) by omega]
    exact congrFun (y.trans b.symm) r
  let k := t/12
  have z : t%12≠0 := fun y => f (Nat.dvd_of_mod_eq_zero y)
  obtain ⟨v,b⟩ := cycle p d a (j:=k+1) (by unfold k;omega)
  obtain ⟨u,c⟩ := cycle p d a (j:=k) (by unfold k;omega)
  have e := same (b.trans c.symm) v u (t:=t%12) (by change t%12≤12;omega)
  rw [←steps_add,←steps_add,show 12*(k+1)+t%12=t+12 by unfold k;omega,
      show 12*k+t%12=t by unfold k;omega] at e
  exact congrFun e r

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
