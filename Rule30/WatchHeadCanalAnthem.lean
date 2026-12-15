import Rule30.WatchHeadCanalPrimeWireResult
import Rule30.WatchHeadCanalAdvance

/-! A direct growing sender. The program alternates one and two
copies of the high symbol. Its second command sees only generated
data. Three successive launches have literal moving tape bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Compass.Pulse (Word)

def pair : Word := [true,true]
def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true] else pair⟩
def target : Plan.Target :=
  ⟨program,⟨1,by change 1<2;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [true] else pair).length≤2
    split <;> decide⟩

def seed (a : Bool) := 0x1e5cba9268729c ^^^ (a.toNat<<<48)
def board (n : Nat) (a : Bool) := lay (site n) 0 (seed a)
def stamp (n : Nat) := 1441+129*n
def cap1 : Nat := 0x73e34d3017af2e5b08
def cap2 : Nat := 0x74873ad20c089bb726a13006f8c6059d661aabcc6e6
def cap3 : Nat := 0x7566c56de2d42bb3049761dbc14b84279e2c130aacdef1d1d86cfd79c44bac4607bd65d06b2e7

variable (n : Nat)

theorem inputBit :
    board n true (site n+49)=true ∧ board n false (site n+49)=false ∧
    flip (board n true) (site n+49)=board n false := by
  unfold board
  rw [show site n+49=site n+1+↑(48:Nat) by omega,upper,upper,complement]
  exact ⟨by decide +kernel,by decide +kernel,by
    rw [show seed true ^^^2^48=seed false by decide +kernel]⟩

private def check (z : Nat) (_ t : Nat) := t==z

private theorem certificate {k z : Nat} (h : inspect (check z) k 0 (seed true)=true) :
    run (board n true) k=lay (site n) k z := by
  obtain ⟨_,y,e,r⟩ := inspected h (site n)
  rw [check,beq_iff_eq] at e
  rw [e,Nat.zero_add] at r
  exact r

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem fieldOne : run (board n true) 18=lay (site n) 18 cap1 :=
  certificate _ (by decide +kernel)

theorem fieldTwo : run (board n true) 118=lay (site n) 118 cap2 :=
  certificate _ (by decide +kernel)

theorem fieldThree : run (board n true) 254=lay (site n) 254 cap3 :=
  certificate _ (by decide +kernel)

theorem written :
    run (board n true) 18 (site n+65)=true ∧
    run (board n true) 118 (site n+164)=true ∧ run (board n true) 118 (site n+158)=true ∧
    run (board n true) 254 (site n+294)=true ∧ run (board n true) 254 (site n+292)=true := by
  rw [fieldOne,fieldTwo,fieldThree,
    show site n+65=site n+1+↑(64:Nat) by omega,upper,
    show site n+164=site n+1+↑(163:Nat) by omega,upper,
    show site n+158=site n+1+↑(157:Nat) by omega,upper,
    show site n+294=site n+1+↑(293:Nat) by omega,upper,
    show site n+292=site n+1+↑(291:Nat) by omega,upper]
  decide +kernel

theorem packet :
    trace (board n true) (site n) 0 1441 ∧ Pulse (run (board n true) 1441) (site n) :=
  signal (by decide +kernel) _

theorem first : Watched.Control.First (board n true) (stamp n) :=
  fires (deliver (packet n).1 (packet n).2 n).1

theorem negative : Off (board n false) (site n) :=
  silent (k:=377) (by decide +kernel) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
