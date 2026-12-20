import Rule30.LampStopBorrowBellCarrierCheck
import Rule30.Packet

/-!
A translation of 12,994 sites west advances the local clock
by three ticks. Iterating gives a spatial period of 363,832.
The two repeated commands use phases of the same stock.
-/
namespace Rule30.LampStop.Borrow.Bell.Carrier
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 9700000
set_option maxRecDepth 12000

open Periodic (column)

def port (a : Bool) : Int := -28-↑(length a)
def radius (a : Bool) (m : Nat) : Int := port a-12994*↑m

variable {x y : Row} {a : Bool} {j : Int}

theorem seeded (a : Bool) : Tape (reel a) (port a) (key a) := by
  rw [port,←initial]
  exact (launch (a:=a) (x:=reel a) (fun _ _=>rfl)).traverse _

theorem echo (h : Tape x j (key a)) :
    Tape x (j-12994) (exit a) := by
  rw [←cycle,show j-12994=j-↑(12994:Nat) by omega]
  exact h.traverse _

private theorem step3 : ∀a : Bool,∀t : Fin 28,
    (exit a).1.testBit t.val=(key a).1.testBit ((t.val+3)%28) ∧
    (exit a).2.testBit t.val=(key a).2.testBit ((t.val+3)%28) := by decide +kernel

private theorem step4 : ∀t : Fin 28,
    (key false).1.testBit ((t.val+4)%28)=(key true).1.testBit t.val ∧
    (key false).2.testBit ((t.val+4)%28)=(key true).2.testBit t.val := by decide +kernel

private theorem extending {k : Int} (h : column x j=column y k) (d : Nat) :
    column x (j-↑d)=column y (k-↑d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    funext t
    rw [show j-↑(d+1)=j-↑d-1 by omega,show k-↑(d+1)=k-↑d-1 by omega,
      Periodic.recover,Periodic.recover y,ih]

theorem copy {k : Int} (h : column x j=column y k) (i : Int) (l : i≤j) (t : Nat) :
    run x t i=run y t (i+(k-j)) := by
  have g := congrFun (extending h (j-i).toNat) t
  rw [show j-↑(j-i).toNat=i by omega,show k-↑(j-i).toNat=i+(k-j) by omega] at g
  simpa only [column,Periodic.high] using congrArg (fun z => z==2) g

theorem advance (h : Tape x j (key a)) (i : Int) (l : i≤j) (t : Nat) :
    run x t (i-12994)=run x (t+3) i := by
  have u : column x (j-12994)=column (run x 3) j := by
    funext r
    have g := step3 a ⟨r%28,by omega⟩
    dsimp only at g
    rw [show (r%28+3)%28=(3+r)%28 by omega] at g
    rw [column,column,←run_add,Periodic.mark,Periodic.mark,(echo h r).2,(echo h r).1,
      (h (3+r)).2,(h (3+r)).1,g.1,g.2]
  rw [copy u _ (by omega),←run_add,show 3+t=t+3 by omega,show i-12994+(j-(j-12994))=i by omega]

theorem copies (h : Tape x j (key a)) (i : Int) (l : i≤j) (m t : Nat) :
    run x t (i-12994*↑m)=run x (t+3*m) i := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [show i-12994*↑(m+1:Nat)=i-12994*↑m-12994 by omega,advance h _ (by omega),ih,
      show t+3+3*m=t+3*(m+1) by omega]

theorem every (a : Bool) (i : Int) (l : i≤port a) :
    reel a (i-363832)=reel a i := by
  change run (reel a) 0 _=_
  rw [show i-363832=i-12994*↑(28:Nat) by omega,copies (seeded a) i l,
    show 0+3*28=28*3 by decide]
  have g : port a≤0 := by unfold port;omega
  exact rolling (a:=a) (x:=reel a) (fun _ _=>rfl) _ i (by omega)

theorem overlap (i : Int) (l : i≤port true) (t : Nat) :
    run (reel true) t i=run (reel false) (t+4) (i+6) := by
  have e : column (reel true) (port true)=column (run (reel false) 4) (port false) := by
    funext r
    have g := step4 ⟨r%28,by omega⟩
    dsimp only at g
    rw [show (r%28+4)%28=(4+r)%28 by omega] at g
    rw [column,column,←run_add,Periodic.mark,Periodic.mark,
      (seeded true r).2,(seeded true r).1,
      (seeded false (4+r)).2,(seeded false (4+r)).1,g.1,g.2]
  rw [copy e i l,←run_add,show 4+t=t+4 by omega,show port false-port true=6 by decide]

end Rule30.LampStop.Borrow.Bell.Carrier
