import Rule30.QueueDialCollisionWave

/-! A live 0110 train. After the first mark, *both* highs of
every flag append 0110. A different input rewrites 0001 forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096

open Copper.Flag (mark carries)

def idle : Word := [false,false,false,true]
def machine : CTS.Program := ⟨4,by decide,fun i =>
  if i.val=0 then [] else if i.val=3 then idle else mark⟩
def input (b : Bool) : Word := [false,b,false,!b]
def now (b : Bool) := Flare.Focus.Path.state machine (input b)
def root (w : Word) := CTS.initial machine w
def flags : Nat → Word
  | 0 => []
  | n+1 => mark++flags n

theorem ranges (m n : Nat) : flags (m+n)=flags m++flags n := by
  induction m with
  | zero => simp [flags]
  | succ m ih => rw [Nat.succ_add,flags,ih,flags,List.append_assoc]

theorem copy (w : Word) : Siren.after (root (mark++w)) 4=root (w++mark++mark) := by
  simp [Siren.after,root,mark,iterateSource,CTS.next,CTS.initial,machine]
  rfl

theorem pass (m : Nat) (v : Word) :
    Siren.after (root (flags m++v)) (4*m)=root (v++flags (2*m)) := by
  induction m generalizing v with
  | zero => simp [flags,Siren.after,iterateSource]
  | succ m ih =>
    rw [flags,List.append_assoc,show 4*(m+1)=4+4*m by omega,Siren.add,copy,
      List.append_assoc,List.append_assoc,ih,Nat.mul_succ,
      Nat.add_comm (2*m) 2,ranges]
    simp [flags,List.append_assoc]

theorem advanceSource (b : Bool) (i j : Nat) :
    now b (i+j)=Siren.after (now b i) j := plus _ _ _

theorem generation (n : Nat) : now true (4*2^n)=root (flags (2^n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ',show 4*(2*2^n)=4*2^n+4*2^n by omega,advanceSource,ih]
    simpa using pass (2^n) []

theorem quietLoop (n : Nat) : now false (4*n)=root idle := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,advanceSource,ih];rfl

theorem never (i : Nat) : ¬carries (now false i).tape := by
  apply Copper.Flag.clean
  rw [show i=4*(i/4)+i%4 by omega,advanceSource,quietLoop]
  have z : ∀ r : Fin 4, Copper.Flag.scan .init (Siren.after (root idle) r.val).tape≠.bad :=
    by decide +kernel
  exact z ⟨_,by omega⟩

theorem infinite (b : Bool) (j : Nat) : live machine (input b) j := by
  intro i _ h
  change (now b i).tape=[] at h
  have f (k : Nat) (g : i≤k) : (now b k).tape=[] := by
    rw [show k=i+(k-i) by omega,advanceSource,Siren.freeze h];exact h
  cases b
  · have e := f (4*i) (by omega)
    rw [quietLoop] at e;contradiction
  have e := f (4*2^i) (by have := Nat.lt_two_pow_self (n:=i);omega)
  have p := Nat.two_pow_pos i
  rw [generation,show 2^i=2^i-1+1 by omega,flags] at e
  contradiction

def count (n : Nat) := 2^(n+1)
def late (n : Nat) := 4*count n+2
def tail (n : Nat) (b : Bool) : Word :=
  if b then false::(flags (count n-1)++mark) else [true]

theorem large (n : Nat) : 10≤late n := by
  unfold late count
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem again (n : Nat) : (now true (4*count n)).tape=mark++flags (count n-1) := by
  have z : now true (4*count n)=root (flags (count n)) := generation _
  rw [z,show flags (count n)=mark++flags (count n-1) by
    have : 0<count n := Nat.two_pow_pos _
    exact congrArg flags (show count n=count n-1+1 by omega)]
  rfl

theorem bodyAt (n : Nat) (b : Bool) :
    (now b (late n)).tape=b::tail n b := by
  rw [late,advanceSource]
  cases b
  · rw [quietLoop];rfl
  have z : now true (4*count n)=root (flags (count n)) := generation _
  rw [z,show flags (count n)=mark++flags (count n-1) by
    have : 0<count n := Nat.two_pow_pos _
    exact congrArg flags (show count n=count n-1+1 by omega)]
  rfl

theorem earlierPair (b : Bool) :
    (now b 5).tape=b::b::[!b] := by cases b <;> rfl

theorem marked (b : Bool) : (∃i,carries (now b i).tape) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨i,h⟩ => never _ h) (by decide)
  exact iff_of_true ⟨4,[],[],rfl⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
