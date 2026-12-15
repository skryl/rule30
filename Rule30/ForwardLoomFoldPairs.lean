import Rule30.ForwardLoomFoldLanguage

/-! The only extra word used by the installer is obtained by
sorting disjoint pairs within the first four fifths of the tape.
A pair (a,b) becomes (a OR b,a AND b). This fixed wiring reads
neither operand. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (group groupSize join tape token)
open Cadence (Flags pad)

def pairs : Nat → Word → Word
  | k+1,a::b::w => (a||b)::(a&&b)::pairs k w
  | _,w => w

def sorted (n : Nat) (w : Word) := pairs (24*n) w
def initialRun (n c : Nat) (s : Flags) := pad s++group true (boundary n c)
def interval (n d : Nat) := 48*n-4*d
def chunk (d : Nat) (p : Bool) := group p (2*d)
def finalRun (n : Nat) := group false (6*n)

theorem sizePairs (k : Nat) (w : Word) : (pairs k w).length=w.length := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      cases w with
      | nil => rfl
      | cons b w => simp only [pairs,List.length_cons,ih]

theorem fixed (m : Nat) {k : Nat} (l : k≤m) (w : Word) :
    pairs k (group true m++w)=group true m++w := by
  induction m generalizing k with
  | zero => rw [show k=0 by omega];rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change true::false::pairs k (group true m++w)=true::false::(group true m++w)
      rw [ih (by omega)]

theorem changeRun (m : Nat) (p : Bool) (k : Nat) (w : Word) :
    pairs (m+k) (group p m++w)=group true m++pairs k w := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,group,group,List.append_assoc,List.append_assoc]
    cases p <;> simp [token,pairs,ih]

theorem changePad {s : Flags} (h : clean s) (k : Nat) (w : Word) :
    pairs (2*s.length+k) (pad s++w)=pad s++pairs k w := by
  induction s with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];rfl
  | cons p s ih =>
    have a := h p (List.mem_cons_self ..)
    have b : clean s := fun _ l => h _ (List.mem_cons_of_mem _ l)
    rw [List.length_cons,show 2*(s.length+1)+k=(2*s.length+k)+1+1 by omega,
      pad,List.append_assoc,List.append_assoc]
    obtain ⟨x,y,z⟩ := p
    cases x <;> cases y <;> cases z <;> simp [Cadence.intro4,pairs,ih b] at a ⊢

variable (n : Nat) {b c : Nat} {s : Flags}

theorem preserved (h : Valid n b s) (a : b≤c) :
    sorted n (input n b c s)=input n b c s := by
  have := h.le
  have t : 24*n=2*s.length+(16*n+2*b) := by rw [h.length,count];omega
  rw [sorted,t,input,changePad h.allowed,tail,core,tape,List.append_assoc,
    fixed _ (show 16*n+2*b≤boundary n c by unfold boundary;omega)]

theorem split (h : Valid n b s) (l : c<b) :
    let p := initialRun n c s
    let d := b-c
    p.length=interval n d ∧
    input n b c s=p++(chunk d false++finalRun n) ∧
    sorted n (input n b c s)=p++(chunk d true++finalRun n) := by
  have := h.le
  have t : 24*n=2*s.length+(boundary n c+(2*(b-c)+0)) := by
    rw [h.length,count,boundary];omega
  have e : input n b c s=initialRun n c s++(chunk (b-c) false++finalRun n) := by
    simp only [input,initialRun,tail,core,tape,endRun,chunk,finalRun,List.append_assoc]
    rw [←join,←join,show 6*n-2*c+2*b=2*(b-c)+6*n by omega]
  refine ⟨?_,e,?_⟩
  · rw [initialRun,List.length_append,width n h,groupSize,boundary,interval,span,count]
    omega
  rw [sorted,t,e,initialRun,List.append_assoc,List.append_assoc,changePad h.allowed,changeRun,
    chunk,changeRun]
  rfl

end Rule30.ForwardLoom.Fold
