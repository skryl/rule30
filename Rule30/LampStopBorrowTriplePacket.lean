import Rule30.LampStopBorrowTriple

/-!
The six reachable control combinations are closed under all
input words. One slot emits three difference bits, the third with
inverted polarity. A five-digit trailer displays each final borrow
in positive polarity, including the cases of zero or one input bit.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def low (s : List Digit) (i : Nat) := (s.getD i (false,false)).2
def sample (s w : List Digit) (t i : Nat) := low (process s (w.take t)) i

theorem circuit (g h r q : Bool) (v : Valid g h r) :
    let s := key g h r
    let a := q ^^ g
    let b := a ^^ h
    sample s (packet q) 1 1=a ∧
    sample s (packet q) 1 5=b ∧
    sample s (packet q) 3 8=(!(b ^^ r)) ∧
    Valid (carry g q) (carry h a) (carry r b) ∧
    trim (process s (packet q))=key (carry g q) (carry h a) (carry r b) := by
  unfold Valid at *
  cases g <;> cases h <;> cases r <;> cases q <;>
    first | solve | simp at v | decide +kernel

theorem terminal (g h r : Bool) (v : Valid g h r) :
    let s := key g h r
    sample s stop 1 1=g ∧ sample s stop 4 7=h ∧ sample s stop 5 8=r := by
  unfold Valid at v
  cases g <;> cases h <;> cases r <;>
    first | solve | simp at v | decide +kernel

variable {x : Row} {j : Int} {t n : Nat} {g h r q : Bool} {w : List Bool}

theorem follow (u v : List Digit) (a : Reads x (j-1) t (u++v)) :
    line x j (t+u.length) n=process (line x j t n) u ∧
      Reads x (j-1) (t+u.length) v := by
  induction u generalizing t with
  | nil => exact ⟨rfl,a⟩
  | cons d u ih =>
    have e : readAt x (j-1) t=d := by simpa using a 0 (by simp)
    have l : Reads x (j-1) (t+1) (u++v) := by
      intro m f
      rw [show t+1+m=t+(m+1) by omega,a _ (by simpa using f)]
      rfl
    rw [List.length_cons,show t+(u.length+1)=t+1+u.length by omega,process,←e,←step]
    exact ih l

theorem trimmed (s u : List Digit) (p : 0<u.length) :
    process s u=process (trim s) u := by
  cases u with
  | nil => simp at p
  | cons d u => rw [process,process,reduced]

theorem partial_line (u v : List Digit) (a : Reads x (j-1) t (u++v))
    (k : Nat) (l : 0<k) (z : k≤u.length) :
    line x j (t+k) n=process (trim (line x j t n)) (u.take k) := by
  have b : Reads x (j-1) t (u.take k ++ (u.drop k ++ v)) := by
    rwa [←List.append_assoc,List.take_append_drop]
  have e := (follow (n:=n) (j:=j) _ _ b).1
  rw [List.length_take,Nat.min_eq_left z,trimmed _ _ (by simp;omega)] at e
  exact e

theorem Ready.next (a : Ready x j t g h r (q::w)) :
    let b := q ^^ g
    Ready x j (t+10) (carry g q) (carry h b) (carry r (b ^^ h)) w := by
  obtain ⟨f,p,s⟩ := a
  obtain ⟨c,d⟩ := follow (n:=9) (j:=j) (packet q) (program w) f
  rw [packet_length] at c d
  rw [trimmed _ _ (by simp),s] at c
  exact ⟨d,(circuit g h r q p).2.2.2.1,by rw [c];exact (circuit g h r q p).2.2.2.2⟩

end Rule30.LampStop.Borrow.Triple
