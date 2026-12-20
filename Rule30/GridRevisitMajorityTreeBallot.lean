import Rule30.GridRevisitMajorityTreeCode

/-!
Each call votes by adding the weight of each one. A second call on the same literals credits the zeroes, settling the total independently of the votes.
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

def vote (u : Input) (n m : Nat) := Population.count m (fun i=>u (n+i))
def block (z : Bool) (n g : Nat) : Program :=
  (set,.pin n)::List.replicate g ((if z then odd else even),.fixed false)

def poll (z : Bool) (n g : Nat) : Nat → Program
  | 0 => []
  | m+1 => poll z n g m ++ block z (n+m) g

theorem sizePoll (z : Bool) (n g m : Nat) : (poll z n g m).length=m*(g+1) := by
  induction m with
  | zero => simp [poll]
  | succ m h => simp [poll,block,h,Nat.succ_mul]

theorem single (z : Bool) (u : Input) (n g : Nat) :
    Credit (block z n g) u (g*(u n==z).toNat) := by
  have repeatOne (i j : Nat) :
      Goes u (List.replicate j ((if z then odd else even),Wire.fixed false))
        (number i (u n)) (number (i+j*(u n==z).toNat) (u n)) := by
    induction j with
    | zero => simp [Goes]
    | succ j h =>
      rw [List.replicate_succ',Nat.succ_mul,←Nat.add_assoc]
      apply h.append
      refine ⟨by cases z <;> trivial,?_⟩
      change Op.next _ false _=_
      cases z
      · rw [if_neg (by decide), (operations _ _).2.2.2.1, lowBit]
        unfold number
        cases u n <;> simp <;> omega
      · rw [if_pos rfl, (operations _ _).2.2.2.2, lowBit]
        unfold number
        cases u n <;> simp <;> omega
  intro a
  exact ⟨_,(one u n a).append (repeatOne _ g),by
    unfold number;cases u n <;> simp <;> omega⟩

theorem weigh (z : Bool) (u : Input) (n g m : Nat) :
    Credit (poll z n g m) u (g*(if z then vote u n m else m-vote u n m)) := by
  induction m with
  | zero => simpa [poll,vote,Population.count] using Credit.nil u
  | succ m h =>
    have t := h.append (single z u (n+m) g)
    rw [←Nat.mul_add] at t
    have l : vote u n m≤m := Population.bound _ _
    rw [show vote u n (m+1)=vote u n m+(u (n+m)).toNat by rfl]
    rw [show (if z then vote u n m else m-vote u n m)+(u (n+m)==z).toNat=
        (if z then vote u n m+(u (n+m)).toNat else m+1-(vote u n m+(u (n+m)).toNat)) by
      cases z <;> cases u (n+m) <;> simp <;> omega] at t
    exact t

theorem firstWeight (u : Input) (n g m : Nat) :
    Credit (poll true n g m) u (g*vote u n m) := weigh true u n g m

theorem lastWeight (u : Input) (n g m : Nat) :
    Credit (poll false n g m) u (g*(m-vote u n m)) := weigh false u n g m

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
