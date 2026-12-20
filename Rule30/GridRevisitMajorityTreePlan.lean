import Rule30.GridRevisitMajorityTreeBallot

/-!
A shape lists the numbers of address bits at successive levels. A level with m bits has m+1 child tables. The argument n is the first free input index, independent of the values on those inputs.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

def sheets (f : Nat → Program) : Nat → Program
  | 0 => []
  | i+1 => sheets f i ++ f i

def lag : List Nat → Nat
  | [] => 26
  | m::t => 13*(m*(lag t+1))+lag t

def fee : List Nat → Nat
  | [] => 0
  | m::t => m*lag t+(m+1)*fee t

def size : List Nat → Nat
  | [] => 4
  | m::t => 2*(m*(lag t+1))+(m+1)*size t

def lead : List Nat → Nat
  | [] => 0
  | m::t => m*(lag t+1)+lead t

def inputs : List Nat → Nat
  | [] => 2
  | m::t => m+(m+1)*inputs t

def child (n m : Nat) (t : List Nat) (i : Nat) := n+m+i*inputs t

def compile : List Nat → Nat → Program
  | [],n => entry n
  | m::t,n => poll true n (lag t) m ++
      sheets (fun i=>compile t (child n m t i)) (m+1) ++ poll false n (lag t) m

def answer (u : Input) : List Nat → Nat → Nat
  | [],n => n
  | m::t,n => answer u t (child n m t (vote u n m))

theorem balance (t : List Nat) : 13*size t=2*(fee t+lag t) := by
  induction t with
  | nil => rfl
  | cons m t h =>
    rw [size,fee,lag,Nat.mul_add 13,Nat.mul_left_comm 13 (m+1),h,
      Nat.mul_left_comm (m+1) 2,Nat.mul_add (m+1),Nat.succ_mul m (lag t),Nat.mul_add m (lag t)]
    omega

theorem bounds (t : List Nat) : 4≤size t ∧ size t≤lag t ∧ lead t+4≤size t := by
  induction t with
  | nil => exact ⟨by decide,by decide,by decide⟩
  | cons m t h =>
    have q := Nat.mul_le_mul_left m h.2.1
    rw [size,lag,lead,Nat.succ_mul m (size t),Nat.mul_add m (Tree.lag t)]
    omega

theorem sheetsLength (h : ∀i,(fml i).length=α) (j : Nat) :
    (sheets fml j).length=j*α := by
  induction j with
  | zero => simp [sheets]
  | succ j a => simp only [sheets,List.length_append,h,a,Nat.succ_mul]

theorem length (t : List Nat) (n : Nat) : (compile t n).length=size t := by
  induction t generalizing n with
  | nil => rfl
  | cons m t h =>
    simp only [compile,List.length_append,sizePoll,size,sheetsLength (fun i=>h (child n m t i))]
    omega

theorem sheetsCredit (h : ∀i,Credit (fml i) u α) (j : Nat) :
    Credit (sheets fml j) u (j*α) := by
  induction j with
  | zero => rw [Nat.zero_mul];exact Credit.nil u
  | succ j a => rw [Nat.succ_mul];exact a.append (h j)

theorem close (t : List Nat) (n : Nat) (u : Input) : Credit (compile t n) u (fee t) := by
  induction t generalizing n with
  | nil => exact leaf u n
  | cons m t h =>
    have q := (firstWeight u n (lag t) m).append
      (sheetsCredit (fun i=>h (child n m t i)) (m+1))
    have r := q.append (lastWeight u n (lag t) m)
    have b : vote u n m≤m := Population.bound _ _
    rw [Nat.mul_sub,Nat.mul_comm (lag t) m] at r
    have l := Nat.mul_le_mul_left (lag t) b
    rw [Nat.mul_comm (lag t) m] at l
    rw [fee, show m*lag t+(m+1)*fee t =
      lag t*vote u n m+(m+1)*fee t+(m*lag t-lag t*vote u n m) by omega]
    exact r

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
