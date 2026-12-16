import Rule30.CopperPadSource

/-! A Binary clock with unit stride. Both headers load 100.
The date is exactly the cost of the first append and both clocks
select the same physical ray for the head of the second command. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass
open Queue (Fast.Clock)
open Queue.Tower.Sentry.Canal
open Queue.Binary (age cost elapsed)
open Queue.Flare.Focus.Path (live)
open Watched.Control.Motion.Vault (Ray.walk)

def west (n : Nat) : Int := 0-41*↑(date n)
def roof (n : Nat) := pin n+4

variable (n : Nat) (b : Bool)

theorem left : Lower (start n b) (west n) 4 := by
  have q : Lower (run (base n) (date n)) 0 4 := by rw [restored];exact (prepared false).1
  intro i
  rw [start,if_neg (by unfold west pin;omega)]
  exact rewound q i

private theorem odd (k : Nat) : 2^k%13≠0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

def sender : Queue.Fast.Clock where
  x := start n b
  d := roof n
  P := 1
  E := age 0 (input n b)
  B := fun j => locate (start n b) (roof n) (west n) (2^j)
  H := (crown n b).returns (k:=4) (by cases b <;> decide +kernel)
  L := by
    intro j
    rw [Nat.one_mul]
    exact found (left n b) (by unfold west roof pin;omega) (odd j)

theorem loaded : Queue.Binary.Loaded (sender n b) program := by
  have g : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (rays b).testBit (4+i.val))=Queue.Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ g
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←crown n b]
  change start n b (pin n+4+↑i.val)=_
  congr 1
  omega

theorem tap : (sender n b).tap 2=pin n := by
  exact (sender n b).locate (crown n b) 2 (by
    change Ray.walk (rays b) (1*2^2)=_
    cases b <;> decide +kernel)

theorem price : cost program 0 true (b::zeros (52+n))=date n := by
  rw [cost,show Queue.Binary.pop 0 true=1 from rfl,
    show Queue.Binary.body (Queue.Binary.emit program 0 true)=4 from rfl,
    List.length_cons,zeros,List.length_replicate,show (4:Nat)=2^2 from rfl,
    ←Nat.pow_succ,←Nat.pow_add,date,span,pads,Nat.add_comm 1]
  congr 2
  omega

theorem timing : elapsed program (input n b) 1=date n := by
  have a := (Queue.Binary.crossed program 0 true (b::zeros (52+n))).2
  rw [price] at a
  change age 0 (input n b)+date n=age 1 (tape n b) at a
  change age 1 (current n b 1).tape-age 0 (input n b)=date n
  rw [generated,show (second (tape n b)).tape=tape n b from rfl,←a]
  omega

theorem advance (i : Nat) (l : live program (input n b) (i+1)) :
    let c := sender n b
    let u := elapsed program (input n b) i
    let s := current n b i
    Queue.Binary.State c s u ∧ Queue.Binary.parse c 3 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Queue.Binary.Move c [2,1] (c.row u) d ↔ d=k) ∧
      u+k=elapsed program (input n b) (i+1) ∧ Queue.Binary.State c (CTS.next s) (u+k) :=
  Queue.Binary.move (loaded n b) rfl l

end Rule30.Copper.Pad
