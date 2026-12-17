import Rule30.BobbinStationArraySource

/-!
The physical samples include every input of the unbounded family and
the first NAND of the source circuit. Use the following copy of the
NAND, which occurs after all of the input observations.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array.Source
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
open Flight (span site)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def date (m k : Nat) (s : Word) : Nat → Nat
  | 0 => span m k+8
  | 1 => span m k+552
  | i+2 => if i<s.length then span m k+(read i+552) else span m (k+1)+5992

def place (m n k : Nat) (s : Word) : Nat → Int
  | 0 | 1 => site m n k 1
  | i+2 => if i<s.length then site m n k 1 else site m n (k+1) 1

def sample (m n k : Nat) (s : Word) (p q : Bool) (i : Nat) :=
  run (input m n s p q) (date m k s i) (place m n k s i)
def high (s : Word) (p q : Bool) := Exact.date Exact.verdict (p::q::s) (circuit s.length)

variable (m n k : Nat) (s : Word) (p q : Bool) {i j : Nat}

theorem ordered (bound : depth s≤m) (lt : i<j) (le : j≤s.length+2) :
    date m k s i<date m k s j := by
  have h : span m (k+1)=span m k+2^m := Nat.succ_mul _ _
  have e : m<2^m := Nat.lt_two_pow_self
  unfold depth store read moment at bound
  match i,j with
  | 0,0 => omega
  | 0,1 => simp [date]
  | 0,j+2 => rw [date,date];unfold read moment; split <;> omega
  | 1,0 | 1,1 => omega
  | 1,j+2 => rw [date,date];unfold read moment; split <;> omega
  | i+2,0 | i+2,1 => omega
  | i+2,j+2 =>
    rw [date,date,if_pos (by omega)]
    unfold read moment; split <;> omega

private theorem room (le : i≤s.length+2) :
    i<(Action.result (p::q::s) (circuit s.length)).length := by
  rw [Action.result,List.length_append,List.length_cons,List.length_cons,
    Action.answers.length,circuit,List.length_cons]
  omega

theorem observation (bound : depth s≤m) (le : i≤s.length+2) :
    sample m n k s p q i=(Action.result (p::q::s) (circuit s.length))[i]'(room s p q le) := by
  obtain ⟨a,b,_,_,c⟩ := raw s p q
  have u : 7616≤store s := by unfold store read;omega
  match i with
  | 0 =>
    change copy m n k s p q 8 1=p
    exact (seen m n k s p q bound _ _ (by omega)).trans a
  | 1 =>
    change copy m n k s p q 552 1=q
    exact (seen m n k s p q bound _ _ (by omega)).trans b
  | i+2 =>
    rw [sample,date,place]
    simp only [Action.result,circuit,Action.answers,List.cons_append,
      List.getElem_cons_succ]
    by_cases h : i<s.length
    · rw [if_pos h,if_pos h,List.getElem_append_left h]
      exact (observed m n k s p q bound h).2.2.2.1
    rw [if_neg h,if_neg h,List.getElem_append_right (by omega)]
    simp only [show i-s.length=0 by omega,List.getElem_cons_zero]
    change copy m n (k+1) s p q 5992 1=Pair.nand p q
    exact (seen _ _ _ _ _ _ bound _ _ (by omega)).trans c

theorem generated (bound : depth s≤m) (le : i≤s.length+2) :
    let t := high s p q i
    let a := sample m n k s p q i
    Fifo.phase t=Exact.phaseOf a ∧
    ∃ ys, line ForwardLoom.Bobbin.source (tape s p q) t=true::ys ∧
      line ForwardLoom.Bobbin.source (tape s p q) (t+1)=ys++Exact.mark a := by
  rw [observation _ _ _ _ _ _ bound le]
  exact Exact.generated _ _ _ _ (room s p q le)

theorem chronological (lt : i<j) (le : j≤s.length+2) :
    high s p q i<high s p q j :=
  Exact.increasing _ _ _ _ _ lt (room s p q le)

end Rule30.Quad.Command.BobbinStation.Bank.Array.Source
