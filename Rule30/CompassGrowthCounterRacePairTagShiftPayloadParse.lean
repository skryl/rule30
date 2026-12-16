import Rule30.CompassGrowthCounterRacePairTagShiftPayloadEffect

/-!
Recover the installation parameters directly from the ordinary
input tape. Count full twelve-bit pairs and inspect their leading
bits. The optional extra zero is the length remainder. There is
no trajectory information in this parser.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
namespace Parse
open Tag (initialLetter A C)

def leading : Nat → Tape → Nat
  | 0,_ => 0
  | k+1,w => if w.head?.getD true then 0 else 1+leading k (w.drop 12)

def index (w : Tape) := leading (w.length/12) w-1
def size (w : Tape) := (w.length/12+index w+3)/13-1
def mark (w : Tape) := decide (w.length%12=1)
def data (w : Tape) (j : Nat) := if j≤index w then w[12*j+5]?.getD false else false

variable {n m j i k : Nat} {b : Bool} {v : Stream}

theorem length (m : Nat) (v : Stream) (b : Bool) (i k : Nat) :
    (Tag.start m v b i k).length=12*k+b.toNat := by
  induction k generalizing i with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [Tag.start,List.length_append,List.length_append,ih,show A.length=6 by rfl,
      show (initialLetter m v i).length=6 by unfold initialLetter;split <;> rfl]
    omega

theorem drop (m : Nat) (v : Stream) (b : Bool) (i k : Nat) :
    (Tag.start m v b i (k+1)).drop 12=Tag.start m v b (i+1) k := by
  rw [Tag.start,initialLetter];split <;> rfl

theorem prefix_length (m : Nat) (v : Stream) (b : Bool) (i k : Nat) :
    leading k (Tag.start m v b i k)=min k (m+1-i) := by
  induction k generalizing i with
  | zero => simp [leading]
  | succ k ih =>
    rw [leading,drop,ih,Tag.start,initialLetter]
    split
    · rw [show (C (v i)++(A++Tag.start m v b (i+1) k)).head?.getD true=false by rfl,
        if_neg (by decide)]
      omega
    rw [show (A++(A++Tag.start m v b (i+1) k)).head?.getD true=true by rfl,if_pos rfl]
    omega

theorem value (v : Stream) (b : Bool) (l : j<k) (h : i+j≤m) :
    (Tag.start m v b i k)[12*j+5]?.getD false=v (i+j) := by
  induction j generalizing i k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [Tag.start,initialLetter,if_pos (by omega)];rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have p := ih (i:=i+1) (k:=k) (by omega) (by omega)
      rw [←drop m v b i k,List.getElem?_drop,show 12+(12*j+5)=12*(j+1)+5 by omega,
        show i+1+j=i+(j+1) by omega] at p
      exact p

theorem coordinates (a : room n m) (b : Bool) (v : Stream) :
    let w := Tag.input n m b v
    size w=n ∧ index w=m ∧ mark w=b := by
  dsimp only
  have e : (Tag.input n m b v).length=12*count n m+b.toNat := length ..
  have h := a.counts
  have x : (Tag.input n m b v).length/12=count n m := by rw [e];cases b <;> simp <;> omega
  have p : index (Tag.input n m b v)=m := by
    rw [index,x,Tag.input,prefix_length];omega
  refine ⟨?_,p,?_⟩
  · rw [size,p,x]
    unfold block at h
    omega
  rw [mark,e]
  cases b <;> simp

theorem bits (a : room n m) (b : Bool) (v : Stream) (l : j≤m) :
    data (Tag.input n m b v) j=v j := by
  rw [data,(coordinates a b v).2.1,if_pos l]
  have h := a.counts
  have e := value (k:=count n m) (i:=0) (j:=j) (m:=m) v b (by omega) (by omega)
  rw [Nat.zero_add] at e
  exact e

theorem unchanged {u : Stream} (h : ∀j≤m,u j=v j) (b : Bool) (i k : Nat) :
    Tag.start m u b i k=Tag.start m v b i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Tag.start,Tag.start,ih,initialLetter,initialLetter]
    split
    · rename_i a;rw [h i a]
    rfl

theorem roundtrip (a : room n m) (b : Bool) (v : Stream) :
    Tag.input n m b (data (Tag.input n m b v))=Tag.input n m b v :=
  unchanged (fun _ h => bits a b v h) _ _ _

end Parse

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
