import Rule30.TwoReachRaceSteer

/-!
Two first-halt streams participate in an arithmetic instruction chain.
The final phase is a generated operand. At fixed time in the first
opening, changing the selected bit affects the combined result exactly
when subtraction borrows on a unit and the second bank can overflow.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Arrival (choose)
open Motion (program charge)

def load (v w : Nat) : Setup := ⟨Transfer.first v,Transfer.rest v w⟩

theorem width (v w : Nat) : (load v w).width=w := Transfer.rest.length ..

theorem value {v w : Nat} (small : v<4^(w+1)) : (load v w).value=v := Transfer.amount.correct small

def Setup.finalValue (b : Setup) (y : Row) (k n : Nat) :=
  b.read k b.handoff (b.release y n)

variable (b : Setup) (r : Router) (a : Rearm.Command) (n k z : Nat) (q e : Bool)

theorem generated (p : 0<n) :
    let x := b.tape (program r a) n k z q
    let y := b.route n r a x e
    let m := choose (charge r a q e) n
    b.finalValue y k m=(z+m)%2^(k+1) ∧
      b.mixed y m=(decide ((z+m)%2=1) ^^ decide (b.value+1=4^(b.width+1))) := by
  have h := (b.steer r a n k z q e p).cycle _ (Nat.le_refl _)
  exact ⟨h.last,h.wrap⟩

def observe (b : Setup) (r : Router) (a : Rearm.Command) (n k z : Nat) (q e : Bool) :=
  b.mixed (b.route n r a (b.tape (program r a) n k z q) e) 0

theorem before (p : 0<n) :
    observe b r a n k z q e=
      (decide (z%2=1) ^^ (!charge r a q e && decide (b.value+1=4^(b.width+1)))) := by
  have h := (b.steer r a n k z q e p).cycle 0 (Nat.zero_le _)
  unfold observe
  rw [h.write,Setup.carry,Nat.add_zero]
  cases charge r a q e <;> simp [choose,show 0≠n by omega]

theorem intervention (p : 0<n) :
    observe b r a n k z q true≠observe b r a n k z q false ↔
      a.a=0 ∧ b.value+1=4^(b.width+1) := by
  rw [before _ _ _ _ _ _ _ _ p,before _ _ _ _ _ _ _ _ p]
  unfold charge
  cases r.issue q <;> cases decide (z%2=1) <;>
    by_cases ha : a.a=0 <;> by_cases hb : b.value+1=4^(b.width+1) <;> simp [ha,hb]

variable {d g : Shape} (x : Job d) (y : Job g) (h : Nat) (f : Decision.Table)

theorem operands (p : 0<n) :
    let u := Decision.compile x y h f
    let v := b.tape (program u a) n k z q
    let t := b.outlet (program u a) n v
    let m := choose (f q (tied x y h) && decide (a.a=0)) n
    Recurrent.frame v (8+Decision.slots d g h) 5=tied x y h ∧
      run v (13*Decision.rounds d g h) (2-6*(Decision.rounds d g h:Int))=f q (tied x y h) ∧
      Rearm.Step (Rearm.align (u.exit v false) a) a ∧
      (∀ i, i≤m → Cycle b t k z m i) ∧
      b.finalValue t k m=(z+m)%2^(k+1) ∧
      b.mixed t m=(decide ((z+m)%2=1) ^^ decide (b.value+1=4^(b.width+1))) := by
  let u := Decision.compile x y h f
  have l := b.steer u a n k z q false p
  obtain ⟨_,v,w⟩ := Decision.raw x y h f l.seen
  rw [l.input] at w
  have c := l.cycle
  have last := generated b u a n k z q false p
  dsimp only [u,charge] at c last
  rw [Decision.issue,Bool.xor_false,natural] at c last
  exact ⟨v,w,l.subtract,c,last⟩

theorem complete (p : 0<n) (fits : n<2^(k+1)) (small : d.m+1≤5) :
    let u := Motion.choose x y d.limit
    let v := b.tape (program u Motion.zero) n k 0 q
    let t := b.outlet (program u Motion.zero) n v
    let m := choose (tied x y d.limit) n
    (b.finalValue t k m=n ↔ EqualTime x y) ∧
    (b.finalValue t k m=0 ↔ ¬EqualTime x y) := by
  have c := (operands b Motion.zero n k 0 q x y d.limit (fun _ t => t) p).2.2.2.2.1
  dsimp only [Motion.zero,Rearm.loop] at c
  rw [decide_eq_true rfl,Bool.and_true,Nat.zero_add] at c
  dsimp only [Motion.choose,Motion.zero,Rearm.loop]
  rw [c,←end_tie x y (Shape.complete_to_five small)]
  cases tied x y d.limit <;> simp [choose,Nat.mod_eq_of_lt fits] <;> omega

end Rule30.Two.Reach.Race.Timed
