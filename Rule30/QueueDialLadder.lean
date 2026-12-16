import Rule30.QueueDialSquare

/-! Iterating a right inverse of one full cyclic-tag generation.
The two chunks 0 and 10 have preimages 0100 and 10. The recursive
word u n thus emits u (n−1) from scratch on each pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
open Compass.Pulse (Word)
open Flare.Focus.Path (live plus)
open Square (machine)

def pair : Word := [true,false]
def u : Nat → Word
 | 0 => [false]
 | n+1 => u n ++ pair ++ u n

def seed (n : Nat) (b : Bool) := u n ++ (if b then u n else []) ++ pair
def init (w : Word) := CTS.initial machine w
def pass (n : Nat) (b : Bool) := (seed n b).length
def Emits (x y : Word) := ∀w : Word,
  iterateSource CTS.next (init (x++w)) x.length=init (w++y)

theorem separate {x y z r : Word} (h : Emits x y) (g : Emits z r) :
    Emits (x++z) (y++r) := by
  intro w
  rw [List.length_append,plus,List.append_assoc,h,List.append_assoc,g,List.append_assoc]

theorem copies : Emits pair pair := by intro w;simp [init,CTS.initial,CTS.next,machine,iterateSource,pair]

theorem generated (n : Nat) : Emits (u (n+1)) (u n) := by
  induction n with
  | zero => intro w;simp [init,CTS.initial,CTS.next,machine,iterateSource,u,pair]
  | succ n ih => exact separate (separate ih copies) ih

theorem regenerated (n : Nat) (b : Bool) :
    Emits (seed (n+1) b) (seed n b) := by
  unfold seed
  apply separate _ copies
  apply separate (generated n)
  cases b
  · intro w;simp [init,iterateSource]
  exact generated n

theorem nextRound (n : Nat) (b : Bool) :
    iterateSource CTS.next (init (seed (n+1) b)) (pass (n+1) b)=init (seed n b) := by
  simpa only [List.append_nil,List.nil_append] using regenerated n b []

def cost : Nat → Bool → Nat
 | 0,_ => 0
 | n+1,b => pass (n+1) b+cost n b

theorem lands (n : Nat) (b : Bool) :
    iterateSource CTS.next (init (seed n b)) (cost n b)=Square.start (!b) false := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih => rw [cost,plus,nextRound,ih]

def gap : Nat → Nat
 | 0 => 0
 | n+1 => (u (n+1)).length+gap n

theorem costs (n : Nat) : cost n true=gap n+cost n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost,cost,gap,ih]
    simp [pass,seed,List.length_append]
    omega

theorem growth (n : Nat) : (u (n+1)).length=2*((u n).length+1) := by
  simp [u,pair];omega

theorem even (n : Nat) : gap n%2=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gap,growth];omega

theorem delay (n : Nat) : 2*n≤cost n true := by
  induction n with
  | zero => simp
  | succ n ih => rw [cost,pass,seed,List.length_append,show pair.length=2 from rfl];omega

theorem discard (m : Nat) (w : Word) :
    iterateSource CTS.next (init (List.replicate (2*m) false++w)) (2*m)=init w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2+2*m by omega,plus,Nat.add_comm 2,List.replicate_succ,List.replicate_succ]
    simpa [init,CTS.initial,CTS.next,machine,iterateSource] using ih

def pad (n : Nat) (b : Bool) := if b then 0 else gap (n+1)
def tape (n : Nat) (b : Bool) := List.replicate (pad n b) false ++ seed (n+1) b
def start (n : Nat) (b : Bool) := init (tape n b)
def state (n : Nat) (b : Bool) := iterateSource CTS.next (start n b)
def finish (n : Nat) := cost (n+1) true
def count (n : Nat) := finish n+2

variable (n : Nat) (b : Bool)

theorem initial : state n b (pad n b)=init (seed (n+1) b) := by
  have g : pad n b=2*(pad n b/2) := by unfold pad;split <;> have := even (n+1) <;> omega
  rw [state,start,tape,g,discard]

theorem clocked : pad n b+cost (n+1) b=finish n := by
  cases b
  · exact (costs _).symm
  simp [finish,pad]

theorem square (i : Nat) : state n b (finish n+i)=Square.state (!b) false i := by
  rw [←clocked n b,Nat.add_assoc,state,plus,←state,initial,plus,lands]
  rfl

theorem checkpoint :
    (state n b (count n)).tape=[b,false] := by
  rw [count,square]
  cases b <;> rfl

theorem generatedZero :
    (state n false (count n+1)).tape=[false] ∧ (state n false (count n+2)).tape=[] := by
  rw [count,Nat.add_assoc,Nat.add_assoc,square,square]
  exact ⟨rfl,rfl⟩

theorem productive (i : Nat) :
    (state n true (count n+2*i)).tape=[true,false] ∧
    (state n true (count n+2*i+1)).tape=[false,true,false] := by
  rw [count,Nat.add_assoc,Nat.add_assoc,square,square]
  exact Square.cycle false i

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
