import Rule30.GridRevisitMajorityTreeBounds

/-!
The compiler makes two bare copies of each address input, one before and one after its children. Leaf operands appear exactly once. No other input indices occur.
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

variable {path : List Nat}

def copies (l : Program) (i : Nat) := (l.map Prod.snd).count (.pin i)

theorem addCopies (r y : Program) (i : Nat) :
    copies (r++y) i=copies r i+copies y i := by simp [copies]

private theorem always (g : Nat) (o : Op) (i : Nat) :
    copies (List.replicate g (o,Wire.fixed false)) i=0 := by
  induction g with
  | zero => rfl
  | succ g h => simpa [List.replicate_succ,copies,List.count_cons] using
      (show copies (List.replicate g (o, Wire.fixed false)) i=0 from h)

theorem copiesPoll (z : Bool) (n g m i : Nat) :
    copies (poll z n g m) i=if n≤i ∧ i<n+m then 1 else 0 := by
  induction m with
  | zero => rw [if_neg (by omega)];rfl
  | succ m h =>
    have y (o : Op) (w : Program) :
        copies ((o,Wire.pin (n+m))::w) i=copies w i+(if n+m=i then 1 else 0) := by
      simp [copies,List.count_cons]
    rw [poll,addCopies,h,block,y,always]
    split <;> split <;> split <;> omega

def Range (l : Program) (n a : Nat) :=
  ∀i, if n≤i ∧ i<n+a then 1≤copies l i ∧ copies l i≤2 else copies l i=0

private theorem union {f : Nat → Program} {d : Nat} (h : ∀j,Range (f j) (n+j*d) d)
    (m : Nat) : Range (sheets f m) n (m*d) := by
  intro i
  induction m with
  | zero => rw [if_neg (by omega)];rfl
  | succ m e =>
    have r := h m i
    rw [sheets,addCopies,Nat.succ_mul]
    split at e <;> split at r <;> split <;> omega

theorem coverage (t : List Nat) (n : Nat) : Range (compile t n) n (inputs t) := by
  induction t generalizing n with
  | nil =>
    intro i
    simp [copies,compile,entry,List.count_cons,inputs]
    repeat' split
    all_goals omega
  | cons m t a =>
    intro i
    have h := union (f:=fun j=>compile t (child n m t j)) (n:=n+m) (d:=inputs t)
      (fun j=>a (child n m t j)) (m+1) i
    rw [compile,addCopies,addCopies,copiesPoll,copiesPoll,inputs]
    split at h <;> split <;> split <;> omega

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
