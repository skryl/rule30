import Rule30.DoubleRelayFold

/-!
The tape depends on X and floor(Y/2). Complete groups use 00000.
The remainder uses 000b0 with b the low bit of the upper counter
encoded by digit 0 or 2. Each X unit uses 00022.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape flow low)

def unit : Tape := [0,0,0,0,0]
def tail (b : Bool) : Tape := [0,0,0,if b then 2 else 0,0]
def back : Tape := [0,0,0,2,2]

def copies (ds : Tape) : Nat → Tape → Tape
  | 0,rs => rs
  | n+1,rs => ds++copies ds n rs

def slice (n : Nat) (b : Bool) (rs : Tape) := copies unit n (tail b++rs)

def levels (n : Nat) : Tape :=
  if h : n=0 then [0,0]
  else copies back n (slice (n/2) (low n) (levels (n/2)))
termination_by n
decreasing_by omega

def front (n : Nat) := slice (n/2) (low n) (levels (n/2))

theorem positive (n : Nat) (h : 0<n) : levels n=copies back n (front n) := by
  rw [levels,dif_neg (by omega)];rfl

theorem zero : levels 0=[0,0] := by rw [levels,dif_pos rfl]

namespace Part

def tape : Part → Tape
  | .debit a n b => slice n b (levels (a+n))
  | .credit r h => copies back (r+1) (front (r+1+h))
  | .finish => [0,0]

def block : Part → Tape
  | .debit _ 0 b => tail b
  | .debit _ (_+1) _ => unit
  | .credit _ _ => back
  | .finish => [0,0]

def rest (k : Part) : Tape := match k.resume with
  | none => []
  | some j => j.tape

def opening (a y : Nat) := debit a (y/4) (low (y/2))

theorem initial (a y : Nat) : (opening a y).start (low y)=begin a y := by
  rw [opening,start,show y/4=y/2/2 by omega,half,half]

theorem landing (n : Nat) : (arrive n).tape=levels n := by
  cases n with
  | zero => exact Fold.zero.symm
  | succ n => rw [positive _ (by omega)];rfl

theorem split (k : Part) : k.tape=k.block++k.rest := by
  cases k with
  | debit a n b =>
    cases n with
    | zero =>
      change slice 0 b (levels (a+0))=tail b++(arrive a).tape
      rw [landing];rfl
    | succ n =>
      change unit++slice n b (levels (a+(n+1)))=unit++slice n b (levels (a+1+n))
      rw [show a+(n+1)=a+1+n by omega]
  | credit r h =>
    cases r with
    | zero =>
      change back++front (1+h)=back++slice ((h+1)/2) (low (h+1)) (levels (0+(h+1)/2))
      rw [Nat.add_comm 1,Nat.zero_add];rfl
    | succ r =>
      change back++copies back (r+1) (front (r+1+1+h))=
        back++copies back (r+1) (front (r+1+(h+1)))
      rw [show r+1+1+h=r+1+(h+1) by omega]
  | finish => rfl

theorem length (k : Part) : k.block.length=k.steps := by
  cases k with
  | debit a n b => cases n <;> rfl
  | credit | finish => rfl

theorem nonempty (k : Part) : 0<k.steps := by cases k <;> simp [steps]

theorem change (k : Part) (q : Bool) : flow k.block q=k.out q := by
  cases k with
  | debit a n b => cases n <;> cases b <;> cases q <;> rfl
  | credit | finish => cases q <;> rfl

end Part

theorem copiesLength (ds : Tape) (n : Nat) (rs : Tape) :
    (copies ds n rs).length=ds.length*n+rs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ];omega

theorem sliceLength (n : Nat) (b : Bool) (rs : Tape) :
    (slice n b rs).length=5*n+5+rs.length := by
  rw [slice,copiesLength,List.length_append,show unit.length=5 by rfl,show (tail b).length=5 by rfl]
  omega

theorem bound (n : Nat) : (levels n).length≤20*n+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · rw [h,zero];decide
    have k := ih (n/2) (by omega)
    rw [positive n (by omega),copiesLength,front,sliceLength,show back.length=5 by rfl]
    omega

theorem area (a y : Nat) : (Part.opening a y).tape.length≤20*a+25*(y/4)+7 := by
  rw [Part.opening,Part.tape,sliceLength]
  have := bound (a+y/4);omega

end Rule30.Two.Feedback.Five.Watch.Fold
