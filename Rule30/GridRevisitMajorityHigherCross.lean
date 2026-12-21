import Rule30.GridRevisitMajorityHigherLever

/-!
An arbitrary-length zero corridor transmits one generated bit into two consecutive stored cells. At the first contact the leading cell is toggled. At the next cell the write is nonlinear.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever

def odd (k : Nat) := decide (k%2=1)
def tick (j : Nat) := j/2+1
def action (j : Nat) (a h d : Bool) := (d ^^ (odd ((j+1)/2) && h)) ^^ (h || a)

variable {x : Tape} {n j : Nat} {a : Bool}

structure Corridor (x : Tape) (n j : Nat) (a : Bool) : Prop where
  leading : x (n+1)=a
  pair : (x (n+1) || x n)=a
  clear : ∀ k<j, x (n+2+k)=false

theorem cross (h : Corridor x n j a) :
    let u := x (n+2+j)
    let d := x (n+2+j+1)
    steps x (tick j) (n+2+j)=(u ^^ a) ∧
    steps x (tick (j+1)) (n+2+j+1)=action j a u d := by
  induction j using Nat.strongRecOn generalizing n x with
  | ind j ih =>
    dsimp only
    match j with
    | 0 =>
      rw [show tick 0=1 by rfl,show tick (0+1)=1 by rfl,Nat.add_zero,
        steps,steps,push,h.pair,show n+2+1=n+1+2 by omega,push,h.leading]
      exact ⟨rfl,by simp [action,odd]⟩
    | 1 =>
      have l : x (n+2)=false := h.clear 0 (by decide)
      have c : push x (n+2)=a := by rw [push,h.pair,l];simp
      have g : push x (n+2+1)=(x (n+2+1) ^^ a) := by
        rw [show n+2+1=n+1+2 by omega,push,l,h.leading];simp
      have f : push x (n+2+1+1)=(x (n+2+1+1) ^^ x (n+2+1)) := by
        rw [show n+2+1+1=n+2+2 by omega,push,l];simp
      refine ⟨g,?_⟩
      change push (push x) (n+2+2)=_
      rw [push,g,c,show n+2+2=n+2+1+1 by omega,f]
      cases a <;> cases x (n+2+1) <;> simp [action,odd]
    | j+2 =>
      have e : ∀k≤j, push x (n+2+2+k)=x (n+2+2+k) := by
        intro k hk
        rw [show n+2+2+k=n+2+k+2 by omega,push,h.clear k (by omega),
          Nat.add_assoc (n+2) k 1,h.clear (k+1) (by omega)]
        simp
      have g : x (n+2+2+j+1)=(push x (n+2+2+j+1) ^^ x (n+2+2+j)) := by
        rw [show n+2+2+j+1=n+2+(j+1)+2 by omega,push,h.clear (j+1) (by omega),
          show n+2+(j+1)+1=n+2+2+j by omega]
        simp
      have hd : Corridor (push x) (n+2) j a := by
        have y : push x (n+2+1)=a := by
          rw [show n+2+1=n+1+2 by omega,push,
            show n+1+2=n+2+1 by omega,h.clear 1 (by omega),
            show x (n+2)=false from h.clear 0 (by omega),h.leading]
          simp
        refine ⟨y,?_,fun k l => (e k (by omega)).trans ?_⟩
        · rw [y,push,h.pair,show x (n+2)=false from h.clear 0 (by omega)];simp
        rw [show n+2+2+k=n+2+(k+2) by omega,h.clear _ (by omega)]
      have r := ih j (by omega) hd
      dsimp only at r
      rw [e j (by omega)] at r
      have p : action (j+2) a (x (n+2+2+j)) (x (n+2+2+j+1)) =
          action j a (x (n+2+2+j)) (push x (n+2+2+j+1)) := by
        have l : odd ((j+2+1)/2)=(!odd ((j+1)/2)) := by
          cases g : odd ((j+1)/2) <;> simp [odd] at g ⊢ <;> omega
        rw [action,action,l,g]
        cases x (n+2+2+j) <;> cases odd ((j+1)/2) <;> simp
      rw [show n+2+(j+2)=n+2+2+j by omega,p,
          show tick (j+2)=1+tick j by unfold tick;omega,
          show tick (j+2+1)=1+tick (j+1) by unfold tick;omega,
          steps_add,steps_add]
      exact r

end Higher.Lever

end Rule30.Grid.Revisit.Majority
