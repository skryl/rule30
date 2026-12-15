import Rule30.ForwardLoomSparkSurvive

/-! One length and a moving boundary between U and V. The
rightmost allowed boundary reaches an empty tape. All other
positions stay in the two-token invariant. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state elapsed live reaches)

def size (n : Nat) := 12*(n+1)
def recover (N : Nat) := N/12-1
def countU (n j : Nat) := 3*(n+1)+j
def countV (n j : Nat) := 3*(n+1)-j
def input (n j : Nat) := tape (countU n j) (countV n j)
def full (n : Nat) := input n (n+1)
def index (n : Nat) := time (2*(n+1)) 0
def age (n : Nat) := launch (3*index n) []-launch 0 (full n)

variable (n : Nat) {j : Nat}

theorem recovers : recover (size n)=n := by unfold recover size;omega

theorem width (l : j≤n+1) : (input n j).length=size n := by
  rw [input,length]
  unfold size countU countV
  omega

theorem formula : index n=24*(n+1)-4*pop (n+1) := by
  rw [index,time,popStep,show 2*(n+1)/2=n+1 by omega];omega

theorem margin : size n+8≤index n := by
  rw [formula]
  have := popSmall (n+1)
  unfold size
  omega

theorem start : CTS.initial program (full n)=bank (2*(n+1)) 0 := by
  change cfg 0 (input n (n+1))=_
  rw [input,bank,show countU n (n+1)=2*(2*(n+1))+0 by unfold countU;omega,
    show countV n (n+1)=2*(n+1) by unfold countV;omega]

theorem first : Stops (CTS.initial program (full n)) (index n) := by
  rw [start]
  exact drains _ _ (by omega)

theorem safe (l : j<n+1) : Safe 0 (countU n j) (countV n j) := by
  unfold Safe countU countV;omega

theorem permanent (l : j<n+1) (i : Nat) : ¬CTS.halted (state program (input n j) i) :=
  infinite 0 _ _ i (safe n l)

theorem passes (l : j<n+1) (i : Nat) : ∃t,i≤t ∧ Line (state program (input n j) t) :=
  recurrent (cfg 0 (tape (countU n j) (countV n j))) ⟨_,_,_,rfl,safe n l⟩ i

theorem classification (l : j≤n+1) :
    Halts CTS.next CTS.halted (CTS.initial program (input n j)) ↔ j=n+1 := by
  rcases Nat.lt_or_eq_of_le l with h|h
  · exact iff_of_false (fun ⟨k,r⟩ => permanent n h k r) (Nat.ne_of_lt h)
  subst j
  exact iff_of_true ⟨index n,(first n).1⟩ rfl

theorem earlier (l : j≤n+1) : live program (input n j) (index n) := by
  rcases Nat.lt_or_eq_of_le l with h|h
  · exact fun i _ => permanent n h i
  subst j;exact (first n).2

theorem terminal : (state program (full n) (index n)).tape=[] := (first n).1

theorem ageEq : age n=elapsed program (full n) (index n) := by
  rw [elapsed,terminal];rfl

theorem arrival : launch 0 (full n)+age n=2^(3*index n) := by
  have h : live program (full n) (index n) := earlier n (Nat.le_refl _)
  have z := (reaches h).2
  rw [terminal,Rotor.Front.Pair.Compass.Queue.formula (3*index n) []] at z
  rw [ageEq]
  exact z.trans (Nat.mul_one _)

end Rule30.ForwardLoom.Spark.Source
