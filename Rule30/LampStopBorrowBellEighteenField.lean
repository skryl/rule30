import Rule30.LampStopBorrowBellEighteenPin
import Rule30.LampStopBorrowBellCarrierUniform

/-!
A shift by 930 sites to the west advances the local clock by
two ticks. Nine shifts therefore return the stationary exterior.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open Packet (Has)
open Periodic (column)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def key : Pair := (199279,257007)
def out : Pair := (246427,260859)
def port : Int := -29
def radius (m : Nat) : Int := port-930*↑m

private theorem edge : ∀b : Bool,∀t : Fin 18,
    let p := Packet.evolve (patch b) t.val
    p.testBit (35-t.val)=seed.1.testBit t.val ∧
    (p.testBit (35-t.val) || p.testBit (36-t.val))=seed.2.testBit t.val := by
  decide +kernel

variable {x : Row} {b : Bool} {j : Int}

theorem launch (h : Fits x (board b)) : Tape x (-18) seed := by
  intro t
  let r := t%18
  have l : r=t%18 := rfl
  have u : r<18 := by omega
  have q := region (rolling h (t/18))
  have e := q.after (m:=37-r) r (by omega)
  have a := e (35-r) (by omega)
  have c := e (36-r) (by omega)
  rw [←run_add,show 18*(t/18)+r=t by omega,
    show (-53:Int)+↑r+↑(35-r:Nat)= -18 by omega] at a
  rw [←run_add,show 18*(t/18)+r=t by omega,
    show (-53:Int)+↑r+↑(36-r:Nat)= -18+1 by omega] at c
  rw [←a,←c]
  exact edge b ⟨r,u⟩

theorem seeded (h : Fits x (board b)) : Tape x port key := by
  rw [show port=(-18:Int)-↑(11:Nat) by decide,show key=seek seed 11 by decide +kernel]
  exact (launch h).traverse _

theorem echo (h : Tape x j key) : Tape x (j-930) out := by
  rw [show out=seek key 930 by decide +kernel,show j-930=j-↑(930:Nat) by omega]
  exact h.traverse _

private theorem step2 : ∀t : Fin 18,
    out.1.testBit t.val=key.1.testBit ((t.val+2)%18) ∧
    out.2.testBit t.val=key.2.testBit ((t.val+2)%18) := by decide +kernel

theorem offset (h : Tape x j key) (i : Int) (l : i≤j) (t : Nat) :
    run x t (i-930)=run x (t+2) i := by
  have u : column x (j-930)=column (run x 2) j := by
    funext r
    have g := step2 ⟨r%18,by omega⟩
    dsimp only at g
    rw [show (r%18+2)%18=(2+r)%18 by omega] at g
    rw [column,column,←run_add,Periodic.mark,Periodic.mark,(echo h r).2,(echo h r).1,
      (h (2+r)).2,(h (2+r)).1,g.1,g.2]
  rw [Carrier.copy u _ (by omega),←run_add,show 2+t=t+2 by omega,
    show i-930+(j-(j-930))=i by omega]

theorem copies (h : Tape x j key) (i : Int) (l : i≤j) (m t : Nat) :
    run x t (i-930*↑m)=run x (t+2*m) i := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [show i-930*↑(m+1:Nat)=i-930*↑m-930 by omega,offset h _ (by omega),ih,
      show t+2+2*m=t+2*(m+1) by omega]

theorem every (h : Tape x j key) (i : Int) (l : i≤j) (t : Nat) :
    run x t (i-8370)=run x t i := by
  rw [show i-8370=i-930*↑(9:Nat) by omega,copies h i l]
  have d := h.traverse (j-i).toNat
  rw [show j-↑(j-i).toNat=i by omega] at d
  rw [(d _).1,(d t).1,show (t+2*9)%18=t%18 by omega]

end Rule30.LampStop.Borrow.Bell.Eighteen
