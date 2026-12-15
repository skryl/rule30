import Rule30.WatchHeadCanalDuplexSlices

/-! Exact position of the only possible discordant pair.
All prior pairs, and the entire later suffix, agree on both raw inputs. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Cable.Duplex (valid records Program)
set_option maxRecDepth 4500

def diagonal (w : Bits) : Program := w.map fun c => (c,c)

theorem diagonal_ok (w : Bits) : valid (diagonal w)=true := by
  simp [valid,diagonal,List.all_map]

theorem step (k : Nat) (a b : Bool) (ws zs : Bits) :
    records (k+1) (a::ws) (b::zs)=(a,b)::records k ws zs := by
  rw [records,List.ofFn_succ];rfl

theorem tandem (w ys zs : Bits) (k : Nat) :
    records (w.length+k) (w++ys) (w++zs)=diagonal w++records k ys zs := by
  induction w with
  | nil => simp [diagonal]
  | cons a w h =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,List.cons_append,step,h]
    rfl

def shiftBy (xs : Bits) := xs.tail.count true
def waitBits (xs : Bits) := List.replicate (shiftBy xs) false
def segment (xs : Bits) (n : Nat) (c : Bool) := waitBits xs++padded n c
def delay (xs : Bits) (n : Nat) := shiftBy xs+14*n+1
def earlier (xs : Bits) (n : Nat) := diagonal (waitBits xs++beginBits n)
def later (xs : Bits) (n k : Nat) := records (k-(delay xs n+1)) [false,false,false,false,false]
    [false,false,false,false,false]

theorem offsetLength (xs : Bits) (n : Nat) : (earlier xs n).length=delay xs n := by
  rw [earlier,diagonal,List.length_map,List.length_append,before,waitBits,List.length_replicate,delay];omega

theorem decomposition {xs : Bits} {n k : Nat} (h : delay xs n<k) (c : Bool) :
    records k (segment xs n false) (segment xs n c)=earlier xs n++(false,c)::later xs n k := by
  unfold segment padded later
  rw [←List.append_assoc,←List.append_assoc]
  conv =>
    lhs
    rw [show k=(waitBits xs++beginBits n).length+(k-(delay xs n+1)+1) by rw [List.length_append,before,waitBits,List.length_replicate];unfold delay at *;omega]
  rw [tandem,step];rfl

theorem predicate (xs : Bits) (n k : Nat) (p : Cable.Duplex.Pair) :
    valid (earlier xs n++p::later xs n k)=(p.1 == p.2) := by
  have a : valid (earlier xs n)=true := diagonal_ok _
  have b : valid (later xs n k)=true := Cable.Duplex.matched ..
  unfold valid at *
  rw [List.all_append,List.all_cons,a,b,Bool.true_and,Bool.and_true]

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def copies (w : Bits) := tests B xs n (waitBits xs++west xs n w) (waitBits xs++east xs n w)
def trials := copies B xs n (raw xs n b)

theorem timed : u B xs n+(trials B xs n b).length=K B := fits B xs n _ _

theorem normal : trials B xs n b=
    records (count B xs n) (segment xs n false) (segment xs n (mode xs && !b)) := by
  rw [trials,copies,low,other];rfl

theorem identical : trials B xs n true=records (count B xs n) (segment xs n false) (segment xs n false) := by
  rw [normal,Bool.not_true,Bool.and_false]

variable (a : size xs.length n≤B)
include a

theorem inside : delay xs n<count B xs n := by
  have g := plenty B xs n a
  unfold size Ratio.size at a
  have r : shiftBy xs≤xs.length := by
    have u : xs.tail.count true≤xs.tail.length := List.count_le_length
    rw [List.length_tail] at u
    unfold shiftBy;omega
  unfold delay;omega

theorem pairs : trials B xs n b=
    earlier xs n++(false,mode xs && !b)::later xs n (count B xs n) := by
  rw [normal,decomposition (inside B xs n a)]

theorem checks : valid (trials B xs n b)=(b || !mode xs) := by
  rw [pairs B xs n b a,predicate]
  cases b <;> cases mode xs <;> rfl

theorem qualifier : ((b || mode xs) && valid (trials B xs n b))=b := by
  rw [checks B xs n b a]
  cases b <;> cases mode xs <;> rfl

end Rule30.SparseTag.Tide.Duplex.Challenge
